module
public import TrackPower.Ball
import all TrackPower.Ball
@[expose] public section


/-! A common subexpression in each sample is repeated squaring.
Every square has a nonnegative midpoint. Only odd powers of a
negative midpoint need the asymmetric division rule. -/
namespace TrackPower
open ThreeSat.Enclosure TrackStability

structure Q where
  m : ℕ
  e : ℕ

namespace Q

def unit := Q.mk d 0
def center (x : Q) (b : Bool) : Z := if b then ⟨0,x.m⟩ else ⟨x.m,0⟩
def into (x : Q) (b : Bool) := B.mk (x.center b) x.e
def mul (x y : Q) (b : Bool) :=
  Q.mk (if b then (x.m*y.m+(d-1))/d else x.m*y.m/d)
    ((x.m*y.e+x.e*(y.m+y.e))/d + 2)

def ladder (x : Q) (b : Bool) (k : ℕ) : ℕ → Q
  | 0 => unit
  | j+1 =>
    if k=0 then unit else
    let a := ladder x b (k/2) j
    let u := a.mul a false
    if k%2=0 then u else u.mul x b

def pow (x : Q) (b : Bool) (k : ℕ) :=
  (x.ladder b k 62).into (if k%2=0 then false else b)

theorem into_unit : unit.into false = B.one := by
  simp [into,unit,B.one,B.nat,center,Z.pos]

private theorem rd : (d-1)/d = 0 := Nat.div_eq_of_lt (by unfold d; norm_num)

theorem into_mul (x y : Q) (b : Bool) :
    (x.mul y b).into b = (x.into false).mul (y.into b) := by
  cases b <;> simp [into,center,mul,B.mul,B.size,Z.byNat,Z.mul,Z.mag,rd]

theorem into_sq (x : Q) (b : Bool) :
    (x.mul x false).into false = (x.into b).mul (x.into b) := by
  cases b <;> simp [into,center,mul,B.mul,B.size,Z.byNat,Z.mul,Z.mag,rd]

theorem val_ladder (x : Q) (b : Bool) (k j : ℕ) (h : k < 2^j) :
    ((x.ladder b k j).into (if k%2=0 then false else b)).val =
      (x.into b).val.pow k := by
  induction j generalizing k with
  | zero =>
    have : k = 0 := by simp at h; omega
    subst k
    rw [Box.pow.eq_1]
    simp [ladder,into_unit]
  | succ j ih =>
    rw [Box.pow.eq_1,ladder]
    by_cases hz : k=0
    · simp [hz,into_unit]
    have hk : k/2 < 2^j := by rw [pow_succ] at h;omega
    simp only [hz, ↓reduceIte, ↓reduceDIte]
    by_cases he : k%2=0
    · simp only [he, ↓reduceIte]
      rw [into_sq _ (if k/2%2=0 then false else b), B.val_mul,ih _ hk]
    · simp only [he, ↓reduceIte]
      rw [into_mul,into_sq _ (if k/2%2=0 then false else b),B.val_mul,
        B.val_mul,ih _ hk]

theorem val_pow (x : Q) (b : Bool) (k : ℕ) (h : k < 2^62) :
    (x.pow b k).val = (x.into b).val.pow k :=
  val_ladder x b k 62 h

def take (x : B) (b : Bool) :=
  Q.mk (if b then x.c.n-x.c.p else x.c.p-x.c.n) x.e

def agrees (x : B) (b : Bool) : Bool :=
  if b then Nat.ble x.c.p x.c.n else Nat.ble x.c.n x.c.p

theorem val_take (x : B) (b : Bool) (h : agrees x b = true) :
    ((take x b).into b).val = x.val := by
  cases b <;> simp [agrees,Nat.ble_eq,into,take,B.val,center,Z.val] at h ⊢ <;> omega

end Q
end TrackPower

