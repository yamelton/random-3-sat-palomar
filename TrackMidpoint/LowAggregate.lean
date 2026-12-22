module
public import TrackMidpoint.LowRows
import all TrackMidpoint.LowRows
public import TrackMidpoint.LowCorrection
import all TrackMidpoint.LowCorrection
@[expose] public section


/-! Each widened row has a trailing unit. Its product with a weighted
row stores the latter above the entire 166×8 outer product. The same
addition computes both the raw dot products and the sum needed for bias
correction. -/
namespace TrackMidpoint.Low
open TrackBatch Radix TrackPower.Dense Finset LowRows
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev Mat := Nat → Nat → Nat

def fold (r : Nat) (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k a => Nat.add a (f k)) r

theorem fold_eq (r : Nat) (f : Nat → Nat) : fold r f = ∑ k ∈ range r, f k := by
  induction r with
  | zero => simp [fold]
  | succ r ih =>
    change fold r f + f r = _
    rw [ih,sum_range_succ]

def side (r : Nat) (M : Nat → LowRows.Row) :=
  Nat.sub (fold r (fun k => Nat.add (M k).wideRe (M k).wideIm)) (Nat.mul (Nat.mul 2 r) sentinel)

def accum (r : Nat) (M : Nat → LowRows.Row) (p q : Nat → Nat) :=
  fold r (fun k => Nat.add (Nat.mul (M k).wideRe (p k)) (Nat.mul (M k).wideIm (q k)))

def finish (r sx z : Nat) :=
  Lanes.correct 166 8 r (Nat.mod z sentinel) sx (Nat.div z sentinel)

def read (z i j : Nat) := digit 128 (digit 1024 z i) j

def totals (r : Nat) (x y : Mat) (i : Nat) := total r (x · i) (y · i)

def dots (r : Nat) (x y u v : Mat) (i j : Nat) :=
  product r (x · i) (y · i) (u · j) (v · j)

def cells (r : Nat) (x y u v : Mat) (i j : Nat) :=
  entry r (x · i) (y · i) (u · j) (v · j)

theorem total_word (w n r : Nat) (x y : Mat) :
    ∑ k ∈ range r, (forward w n (x k) + forward w n (y k)) =
      forward w n (totals r x y) := by
  simp only [Lanes.add]
  exact Lanes.sum _ _ _ (fun k i => x k i + y k i)

theorem side_eq {r : Nat} {M : Nat → LowRows.Row} {x y : Mat}
    (hx : ∀ k < r, (M k).wideRe = forward 1024 166 (x k) + sentinel)
    (hy : ∀ k < r, (M k).wideIm = forward 1024 166 (y k) + sentinel) :
    side r M = forward 1024 166 (totals r x y) := by
  have he (k : Nat) (hk : k ∈ range r) :
      (M k).wideRe + (M k).wideIm =
      (forward 1024 166 (x k) + forward 1024 166 (y k)) + 2*sentinel := by
    rw [hx k (mem_range.mp hk),hy k (mem_range.mp hk)]
    ring
  change fold r (fun k => (M k).wideRe + (M k).wideIm) - 2*r*sentinel = _
  rw [fold_eq,sum_congr rfl he,sum_add_distrib,total_word]
  have hs : ∑ _k ∈ range r, 2*sentinel = 2*r*sentinel := by simp; ring
  rw [hs,Nat.add_sub_cancel]

private theorem add_sentinel (a b c d t : Nat) :
    (a+t)*c + (b+t)*d = a*c+b*d+(c+d)*t := by ring

set_option maxHeartbeats 130000 in
theorem accum_eq {r : Nat} {M : Nat → LowRows.Row} {x y u v : Mat} {p q : Nat → Nat}
    (hx : ∀ k < r, (M k).wideRe = forward 1024 166 (x k) + sentinel)
    (hy : ∀ k < r, (M k).wideIm = forward 1024 166 (y k) + sentinel)
    (hu : ∀ k < r, p k = forward 128 8 (u k))
    (hv : ∀ k < r, q k = forward 128 8 (v k)) :
    accum r M p q = Lanes.rect 166 8 (dots r x y u v) +
      forward 128 8 (totals r u v)*sentinel := by
  have he (k : Nat) (hk : k ∈ range r) :
      (M k).wideRe * p k + (M k).wideIm * q k =
      Lanes.rect 166 8 (fun i j => x k i * u k j + y k i * v k j) +
      (forward 128 8 (u k) + forward 128 8 (v k))*sentinel := by
    have h := mem_range.mp hk
    rw [hx k h,hy k h,hu k h,hv k h,add_sentinel]
    have hr : forward 1024 166 (x k) * forward 128 8 (u k) =
        Lanes.rect 166 8 (fun i j => x k i*u k j) := Lanes.outer 166 8 (x k) (u k)
    have hi : forward 1024 166 (y k) * forward 128 8 (v k) =
        Lanes.rect 166 8 (fun i j => y k i*v k j) := Lanes.outer 166 8 (y k) (v k)
    rw [hr,hi,Lanes.rect_add]
  change fold r (fun k => (M k).wideRe * p k + (M k).wideIm * q k) = _
  rw [fold_eq,sum_congr rfl he,sum_add_distrib,← sum_mul,total_word]
  exact congrArg (fun w => w + forward 128 8 (totals r u v)*sentinel)
    (Lanes.rect_sum 166 8 r (fun k i j => x k i * u k j + y k i * v k j))

structure Limits (r : Nat) (x y u v : Mat) : Prop where
  length : r ≤ 2600
  xbound : ∀ k < r, ∀ i < 166, x k i ≤ 2^48
  ybound : ∀ k < r, ∀ i < 166, y k i ≤ 2^48
  ubound : ∀ k < r, ∀ j < 8, u k j ≤ 2^66
  vbound : ∀ k < r, ∀ j < 8, v k j ≤ 2^66

theorem Limits.raw {r : Nat} {x y u v : Mat} (h : Limits r x y u v) :
    Lanes.rect 166 8 (dots r x y u v) < sentinel := by
  rw [sentinel_eq]
  apply Lanes.upper (w:=128*8)
  intro i hi
  rw [pow_mul]
  apply Lanes.upper
  intro j hj
  exact lt_of_le_of_lt (product_le h.length
    (fun k hk => h.xbound k hk i hi) (fun k hk => h.ybound k hk i hi)
    (fun k hk => h.ubound k hk j hj) (fun k hk => h.vbound k hk j hj)) (by decide)

theorem Limits.finish_eq {r sx z : Nat} {x y u v : Mat} (h : Limits r x y u v)
    (hs : sx = forward 1024 166 (totals r x y))
    (hz : z = Lanes.rect 166 8 (dots r x y u v) + forward 128 8 (totals r u v)*sentinel) :
    finish r sx z = Lanes.rect 166 8 (cells r x y u v) := by
  have hp := lt_of_le_of_lt (Nat.zero_le _) h.raw
  change Lanes.correct 166 8 r (z % sentinel) sx (z / sentinel) = _
  rw [hs,hz,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h.raw,
    Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt h.raw,Nat.zero_add]
  exact Lanes.correct_eq (n:=166) (m:=8) (r:=r) (p:=dots r x y u v)
    (x:=totals r x y) (y:=totals r u v) (by decide)
    (fun i hi j hj => correction_le h.length
      (fun k hk => h.xbound k hk i hi) (fun k hk => h.ybound k hk i hi)
      (fun k hk => h.ubound k hk j hj) (fun k hk => h.vbound k hk j hj))

theorem Limits.read_eq {r z : Nat} {x y u v : Mat} (h : Limits r x y u v)
    (hz : z = Lanes.rect 166 8 (cells r x y u v)) {i j : Nat} (hi : i < 166) (hj : j < 8) :
    (read z i j:Int) - 2^127 =
      ∑ k ∈ range r, (((x k i:Int)-2^47)*((u k j:Int)-2^65) +
        ((y k i:Int)-2^47)*((v k j:Int)-2^65)) := by
  have hb (a : Nat) (ha : a < 166) (b : Nat) (hb : b < 8) :
      cells r x y u v a b < 2^128 :=
    entry_lt h.length
      (fun k hk => h.xbound k hk a ha) (fun k hk => h.ybound k hk a ha)
      (fun k hk => h.ubound k hk b hb) (fun k hk => h.vbound k hk b hb)
  unfold read
  rw [hz,Lanes.rect_entry hb hi hj]
  exact entry_eq h.length
    (fun k hk => h.xbound k hk i hi) (fun k hk => h.ybound k hk i hi)
    (fun k hk => h.ubound k hk j hj) (fun k hk => h.vbound k hk j hj)

#print axioms Limits.finish_eq
#print axioms Limits.read_eq
end TrackMidpoint.Low
