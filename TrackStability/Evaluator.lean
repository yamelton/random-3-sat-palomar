module
public import TrackStability.Box
import all TrackStability.Box
public import ThreeSat.Stability.Checks
import all ThreeSat.Stability.Checks
@[expose] public section


/-!
For each cell, evaluate exactly the same plane expression in the Nat
representation. All operations commute with the map back to Plane.
-/
namespace TrackStability

open ThreeSat.Stability ThreeSat.Numeric
open Box

def one := const 1
def g₀ := Box.mk (.pos (7*s/25)) (.pos 0) (.pos 0) 1
def a₀ := Box.mk (.pos (2*s/5)) (.pos 0) (.pos 0) 1

def dual (r : Row) (U V x : Box) :=
  const r.c + x*(const r.v1 + x*(const r.v2 + x*(const r.v3 + x*(const r.v4 + x*const r.v5)))) +
    U*(const r.m10 + V*const r.m11 + U*(const r.m20 + V*(const r.m21 + V*const r.m22)))

structure Coefs where
  pow : Box
  plus : Box
  total : Box
  minus : Box

def init : Coefs := ⟨one,one,one,one⟩

def step (u D E : Box) (j : ℕ) (z : Coefs) : Coefs :=
  let p := z.pow * u
  let k := times (j+2) p
  let t := D*z.plus + k
  ⟨p, t, z.total + t, E*z.minus + k⟩

def atOrder (u D E : Box) : ℕ → Coefs
  | 0 => init
  | j+1 => step u D E j (atOrder u D E j)

def power (x : Box) : ℕ → Box
  | 0 => one
  | j+1 => power x j * x

def iCoef (j : ℕ) (u w : Box) :=
  let F := one-u-w
  let u' := one-u
  let w' := one-w
  let v := one-g₀*w
  let z := one-g₀*u
  let D := (u+g₀*F).quot v
  let E := ((one-g₀)*u).quot z
  let cs := atOrder u D E j
  (u'*u'*w').quot v * cs.total + (u*u*u').quot z * cs.minus

def jCoef (j : ℕ) (u w : Box) :=
  let F := one-u-w
  let v := one-a₀*u
  F.quot v * power ((w+a₀*F).quot v) j

/-- Parameterize the ordered half of the field square by A=x and B=xy.
The full square follows by symmetry. The new denominator is always ≥ 1. -/
def test (f : Box → Box → Box) (r : Row) (x y : Box) : Bool :=
  let V := x*y
  let Z := one+y-V
  let u := (one-V).quot Z
  let w := ((one-x)*y).quot Z
  let residual := dual r x V u + dual r V x w - times 1000000 (f u w + f w u)
  residual.c.check residual.rad

def live (row i j w : Nat) :=
  let x := Box.mk (.pos i) (.pos w) (.pos 0) 0
  let y := Box.mk (.pos j) (.pos 0) (.pos w) 0
  if row < 50 then test (iCoef row) rowsI[row]! x y
  else test (jCoef (row-50)) rowsJ[row-50]! x y

@[simp] theorem val_one : one.val = Check.one := by
  rw [one,val_const]
  rfl

@[simp] theorem val_g : g₀.val = Check.g₀ := by rfl
@[simp] theorem val_a : a₀.val = Check.a₀ := by rfl

@[simp] theorem val_dual (r : Row) (U V x : Box) :
    (dual r U V x).val = Check.dual r U.val V.val x.val := by
  simp only [dual,Check.dual,val_const,val_add,val_mul]

def Coefs.val (c : Coefs) : Check.Coefs :=
  ⟨c.pow.val,c.plus.val,c.total.val,c.minus.val⟩

theorem val_step (u D E : Box) (j : ℕ) (z : Coefs) :
    (step u D E j z).val = Check.step u.val D.val E.val j z.val := by
  simp only [step,Coefs.val,Check.step,val_add,val_mul,val_times]

theorem val_order (u D E : Box) (j : ℕ) :
    (atOrder u D E j).val = Check.atOrder u.val D.val E.val j := by
  induction j with
  | zero => simp only [atOrder,Check.atOrder,init,Check.init,Coefs.val,val_one]
  | succ j ih => rw [atOrder,Check.atOrder,val_step,ih]

theorem val_total (u D E : Box) (j : ℕ) :
    (atOrder u D E j).total.val = (Check.atOrder u.val D.val E.val j).total :=
  congrArg Check.Coefs.total (val_order u D E j)

theorem val_last (u D E : Box) (j : ℕ) :
    (atOrder u D E j).minus.val = (Check.atOrder u.val D.val E.val j).minus :=
  congrArg Check.Coefs.minus (val_order u D E j)

theorem val_power (x : Box) (j : ℕ) : (power x j).val = Check.power x.val j := by
  induction j with
  | zero => exact val_one
  | succ j ih => rw [power,Check.power,val_mul,ih]

theorem val_i (j : ℕ) (u w : Box) :
    (iCoef j u w).val = Check.iCoef j u.val w.val := by
  simp only [iCoef,Check.iCoef,val_total,val_last,val_quot,val_add,val_sub,val_mul,
    val_one,val_g]

theorem val_j (j : ℕ) (u w : Box) :
    (jCoef j u w).val = Check.jCoef j u.val w.val := by
  simp only [jCoef,Check.jCoef,val_power,val_quot,val_add,val_sub,val_mul,val_one,val_a]

theorem val_test {f : Box → Box → Box} {g : Plane → Plane → Plane}
    (h : ∀ x y, (f x y).val = g x.val y.val) (r : Row) (x y : Box) :
    test f r x y = true ↔ Check.test g r x.val y.val = true := by
  simp only [test,Check.test,Box.check_iff,val_add,val_sub,val_mul,val_dual,
    val_times,val_one,val_quot,h,decide_eq_true_eq,show ((1000000:ℕ):ℤ) = denom by decide]

/-- Row numbers 0 through 49 refer to the first certificate, 50 through 57 to the second. -/
def subject (row : ℕ) : Plane → Plane → Bool :=
  if row < 50 then Check.test (Check.iCoef row) rowsI[row]!
  else Check.test (Check.jCoef (row-50)) rowsJ[row-50]!

theorem live_at (row i j w : ℕ) :
    live row i j w = true ↔ atCell (subject row) i j w = true := by
  have hn (a b c : ℕ) :
      (Box.mk (.pos a) (.pos b) (.pos c) 0).val = ⟨a,b,c,0⟩ := by simp [Box.val]
  by_cases hr : row < 50
  · simp only [live,atCell,subject,if_pos hr,val_test (val_i row),hn,Int.natCast_zero]
  · simp only [live,atCell,subject,if_neg hr,val_test (val_j (row-50)),hn,Int.natCast_zero]

end TrackStability
