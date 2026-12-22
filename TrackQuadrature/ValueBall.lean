module
public import TrackReference.WindowCodec
import all TrackReference.WindowCodec
public import TrackReference.Pivot
import all TrackReference.Pivot
@[expose] public section


/-! Arithmetic for the window score. Here the denominator is 2^260
and the intervals are midpoint-radius balls, as in SatBall. -/
namespace TrackWindowScore
open ThreeSat Enclosure TrackPower TrackPower.Moment TrackStability TrackReference.Windows
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def sq (x : B) : B :=
  let v := (B.one.mul B.one).mul x
  v.mul v

def squareBox (x : Box) : Box :=
  let v := ((1:Box)*1)*x
  v*v

theorem pow_two (x : Box) : x.pow 2 = squareBox x := by
  have z : x.pow 0=1 := by rw [Box.pow.eq_1]; simp
  have u : x.pow 1=((1:Box)*1)*x := by
    rw [Box.pow.eq_1]
    simp [z]
  rw [Box.pow.eq_1]
  simp [u,squareBox]

theorem val_sq (x : B) : (sq x).val = x.val.pow 2 := by
  simp only [pow_two,sq,squareBox,B.val_mul,B.val_one]

def zmax (a b : Z) : Z := ⟨a.p+(b.p+a.n-(a.p+b.n)),a.n⟩
def zlo (x : B) := x.c.add ⟨0,x.e⟩
def zhi (x : B) := x.c.add ⟨x.e,0⟩

theorem val_max (x y : Z) : (zmax x y).val = max x.val y.val := by
  simp only [zmax,Z.val]
  omega
theorem val_lo (x : B) : (zlo x).val = x.val.lo := by
  simp [zlo,Z.val,B.val,Box.lo,Z.add]
  omega
theorem val_hi (x : B) : (zhi x).val = x.val.hi := by
  simp [zhi,Z.val,B.val,Box.hi,Z.add]
  omega

def tie (l h : Z) : B := ⟨(l.add h).byNat 2,(h.p+l.n-(h.n+l.p))/2+1⟩

theorem tie_ok (l h : Z) (hl : l.val≤h.val) :
    (tie l h).val = Box.tie l.val h.val := by
  have e : ((h.p+l.n-(h.n+l.p):ℕ):ℤ) = h.val-l.val := by
    unfold Z.val at *
    omega
  simp only [tie,B.val,Z.val_byNat,Z.val_add,Int.natCast_add,Int.natCast_ediv,e,Box.tie]
  norm_num

def larger (x y : B) := tie (zmax (zlo x) (zlo y)) (zmax (zhi x) (zhi y))
theorem larger_ok (x y : B) : (larger x y).val = Value.larger x.val y.val := by
  have bounds (a : B) : a.val.lo≤a.val.hi := by
    simp only [Box.lo,Box.hi,B.val]
    omega
  unfold larger Value.larger
  rw [tie_ok] <;> simp only [val_max,val_lo,val_hi]
  exact max_le_max (bounds x) (bounds y)

def pick (a b : Z) := 1-((a.p+b.n)-(a.n+b.p))

theorem pick_le {x y : Z} (h : x.val≤y.val) : pick x y=1 := by
  unfold pick
  unfold Z.val at h
  omega

theorem pick_gt {x y : Z} (h : ¬ x.val≤y.val) : pick x y=0 := by
  unfold pick
  unfold Z.val at h
  omega

theorem scale_one (x : B) : x.scale 1=x := by
  cases x
  simp [B.scale,Z.smul]
theorem scale_zero (x : B) : x.scale 0=B.zero := by
  simp [B.scale,B.zero,B.nat,Z.smul,Z.pos]

private theorem pivot_pos (k n : ℕ) (p : 0<k) : 0<natPivot k n := by
  induction n with
  | zero =>
    change 0<2^(k.log2/2+1)
    positivity
  | succ n ih =>
    let t := natPivot k n
    change 0<(t+k/t)/2
    have pt : 0<t := ih
    by_cases h : t=1
    · rw [h,Nat.div_one]
      omega
    · have h' : 2≤t := by omega
      exact Nat.div_pos (h'.trans (Nat.le_add_right _ _)) (by decide)

def low (x : ℕ) :=
  let v := natPivot x 11-1
  if v*v≤x then v else 0

theorem low_eq (x : ℕ) : (low x:ℤ) = Prior.lowRoot (x:ℤ) := by
  by_cases z : x=0
  · subst x
    decide +kernel
  have p := pivot_pos x 11 (Nat.pos_of_ne_zero z)
  have he : ((natPivot x 11-1:ℕ):ℤ) = Linear.pivot x 11-1 := by
    rw [Int.natCast_sub p,natPivot_eq,Int.natCast_one]
  rw [Prior.lowRoot,← he]
  simp only [low,←Int.natCast_mul,Int.ofNat_le]
  split <;> rfl

theorem low_cast (a b : ℕ) :
    (low ((a-b)*d):ℤ) = Prior.lowRoot (((a:ℤ)-b)*D) := by
  by_cases le : b≤a
  · rw [low_eq,Int.natCast_mul,Int.natCast_sub le,cast_d]
  have p : 0<D := by decide
  have neg := mul_neg_of_neg_of_pos (show (a:ℤ)-b<0 by omega) p
  have empty : low 0=0 := by decide +kernel
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge le),Nat.zero_mul,empty,Prior.lowRoot]
  rw [if_neg (by
    intro h
    exact (not_lt.mpr (mul_self_nonneg _)) (lt_of_le_of_lt h neg))]
  rfl

private theorem low_le (x : ℕ) : low x * low x ≤ x := by
  simp only [low]
  split
  · assumption
  · simp

private theorem high_ge (x : ℕ) : x ≤ hi x * hi x := by
  let v := Nat.succ (natPivot x 11)
  change x ≤ (Bool.rec (motive:=fun _ => ℕ) (Nat.succ x) v (Nat.ble x (v*v))) *
    (Bool.rec (motive:=fun _ => ℕ) (Nat.succ x) v (Nat.ble x (v*v)))
  cases h : Nat.ble x (v*v) with
  | true => exact Nat.ble_eq.mp h
  | false =>
    change x≤(x+1)*(x+1)
    nlinarith

def sqrtQ (q : Q) : Q :=
  let l := low ((q.m-q.e)*d)
  let h := hi ((q.m+q.e)*d)
  ⟨(l+h)/2,(h-l)/2+1⟩

theorem root_eq (q : Q) : asBox (sqrtQ q) = Prior.root (asBox q) := by
  let a := (q.m-q.e)*d
  let b := (q.m+q.e)*d
  have ab : a≤b := Nat.mul_le_mul_right d (by omega)
  have h : low a ≤ hi b := by
    by_contra no
    have h' := (low_le a).trans (ab.trans (high_ge b))
    nlinarith
  have hl := low_cast q.m q.e
  have hh : (hi ((q.m+q.e)*d):ℤ) = Prior.highRoot (((q.m:ℤ)+q.e)*D) := by
    rw [highRoot_eq,Int.natCast_mul,Int.natCast_add,cast_d]
  simp only [Prior.root,Box.hi,Box.lo,asBox,←hl,←hh,Box.tie,sqrtQ]
  change Box.mk (((low a+hi b)/2:ℕ):ℤ) (((hi b-low a)/2+1:ℕ):ℤ) = _
  simp [Int.natCast_sub h,a,b]

end TrackWindowScore
