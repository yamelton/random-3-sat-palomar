module
public import TrackPower.Values
import all TrackPower.Values
public import ThreeSat.Prior.Check
import all ThreeSat.Prior.Check
@[expose] public section


/-! Exact dyadic moments. The row and column vectors of powers
are computed once. Nonnegative centres and radii suffice until
the final clamp, which is stored by its two input endpoints. -/
namespace TrackPower.Moment
open ThreeSat Packet Enclosure Reference Prior

def asBox (x : Q) : Box := ⟨x.m,x.e⟩
def uadd (x y : Q) := Q.mk (x.m+y.m) (x.e+y.e)
def times (x : Q) (w : ℕ) := Q.mk (x.m*w) (x.e*w)
def divisor (x : Q) (w : ℕ) := Q.mk (x.m/w) (x.e/w + 2)
def square (x : Q) := x.mul x false
def frac (a b : ℕ) := Q.mk (a*d/b) 2
def rise (x : Q) (k : ℕ) := x.ladder false k 62

@[simp] theorem as_into (x : Q) : (x.into false).val = asBox x := by
  simp [Q.into,Q.center,B.val,TrackStability.Z.val,asBox]

@[simp] theorem as_uadd (x y : Q) : asBox (uadd x y) = asBox x + asBox y := by
  simp only [uadd,asBox,Int.natCast_add];rfl

@[simp] theorem as_times (x : Q) (w : ℕ) :
    asBox (times x w) = (asBox x).scale w := by
  simp [times,asBox,Box.scale,mag_abs]

@[simp] theorem as_divisor (x : Q) (w : ℕ) :
    asBox (divisor x w) = (asBox x).div w := by
  simp [divisor,asBox,Box.div]

@[simp] theorem as_mul (x y : Q) :
    asBox (x.mul y false) = asBox x * asBox y := by
  rw [← as_into, Q.into_mul, B.val_mul,as_into,as_into]

@[simp] theorem as_frac (x y : ℕ) : asBox (frac x y) = Box.rat x y := by
  simp [asBox,frac,Box.rat,Box.int,Box.div]

theorem as_rise (x : Q) (k : ℕ) (h : k < 2^62) :
    asBox (rise x k) = (asBox x).pow k := by
  simpa [Q.pow,rise] using Q.val_pow x false k h

def rawVec (L : Atoms) (k : ℕ) :=
  L.map fun p => rise (frac p.1 (2^65)) k

def wtVec (L : Atoms) (k : ℕ) :=
  L.map fun p => times (rise (frac p.1 (2^65)) k) p.2

theorem raw_eq (L : Atoms) (k : ℕ) (h : k < 2^62) :
    (rawVec L k).map asBox = Prior.raw (singles L) k := by
  simp [rawVec,Prior.raw,singles,Function.comp_def,as_rise _ k h]

theorem wt_eq (L : Atoms) (k : ℕ) (h : k < 2^62) :
    (wtVec L k).map asBox = Prior.scaled (singles L) k := by
  simp [wtVec,Prior.scaled,singles,Function.comp_def,as_rise _ k h]

def fold (a b : List Q) (s : Q) : Q :=
  match a,b with
  | x::xs,y::ys => fold xs ys (uadd s (x.mul y false))
  | _,_ => s

theorem fold_eq (a b : List Q) (s : Q) :
    asBox (fold a b s) = Phase.blend (a.map asBox) (b.map asBox) (asBox s) := by
  induction a generalizing b s with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => rw [fold,ih];simp [Phase.blend]

def prod (a b : List Q) := divisor (fold a b ⟨0,0⟩) (2^65)

theorem as_prod (a b : List Q) :
    asBox (prod a b) = Prior.combine (a.map asBox) (b.map asBox) := by
  rw [prod,as_divisor,fold_eq,Prior.combine,show asBox ⟨0,0⟩ = 0 by
    change _ = Box.int 0
    simp [asBox,Box.int]]
  norm_num

structure Ends where
  l : ℕ
  h : ℕ
  deriving Inhabited

def Ends.val (v : Ends) := Box.tie v.l v.h
def capped (k : ℕ) (x : Q) :=
  let y := square x
  let r := y.e + (3*d/10^11+1)
  let t := rise (frac 2 k) 2
  Ends.mk (y.m-r) (min (y.m+r) (t.m+t.e))

theorem as_capped (k : ℕ) (x : Q) :
    (capped k x).val = clamp k (asBox x) := by
  let y := square x
  let t := rise (frac 2 k) 2
  have E : ((Box.rat 2 k).pow 2) = asBox t := by
    unfold t
    rw [as_rise _ _ (by decide),as_frac]
    rfl
  rw [clamp,E,← as_mul]
  change Box.tie ((y.m-(y.e+(3*d/10^11+1)) : ℕ) : ℤ)
    ((min (y.m+(y.e+(3*d/10^11+1))) (t.m+t.e) : ℕ) : ℤ) =
    Box.tie (max 0 ((asBox y).grow (3*D/10^11+1)).lo)
      (min ((asBox y).grow (3*D/10^11+1)).hi (asBox t).hi)
  have he : ((y.e+(3*d/10^11+1) : ℕ) : ℤ) = y.e+(3*D/10^11+1) := by simp
  apply congrArg₂ Box.tie
  · simp only [Box.lo,Box.grow,asBox];omega
  · simp only [Box.hi,Box.grow,asBox, Nat.cast_min, Int.natCast_add] at *
    rw [he]

end TrackPower.Moment
