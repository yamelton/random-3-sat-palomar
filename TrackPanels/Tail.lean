module
public import TrackPanels.Heads
import all TrackPanels.Heads
@[expose] public section


/-! The sum of the low endpoints is bounded by the common profile. It
leaves room in the inverse cap, including the dyadic rounding at the cap.
The tail guard and the tail inequality then follow from the interval rules. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {k i j : ℕ} {a : Box}

def total (a : Box) : ℕ → I
  | 0 => zero
  | n+1 => add (total a n) (bottom a n)

def mass (a : Box) (n : ℕ) := ∑ j ∈ Finset.range n, qLo (bottom a j)
def point (v : I) (x : ℚ) := qLo v=x ∧ qHi v=x

theorem point.included {v : I} {x : ℚ} (h : point v x) : qEncloses v x :=
  ⟨h.1.le,h.2.ge⟩

theorem point.sum {v w : I} {x y : ℚ} (h : point v x) (t : point w y) :
    point (add v w) (x+y) := by
  simp only [point,qLo,qHi] at h t
  have a : ok v=true := q_valid (point.included h)
  have b : ok w=true := q_valid (point.included t)
  simp only [point,qLo,qHi,add,a,b,Bool.and_self,if_true,Int.cast_add,add_div,
    h.1,h.2,t.1,t.2,and_self]

theorem ForGroup.point_total (g : ForGroup k i a) (n : ℕ) (hn : n≤headSize) :
    point (total a n) (mass a n) := by
  induction n with
  | zero => simp [total,mass,point,qHi,qLo,zero,whole]
  | succ n ih =>
    have h := (g.terms n hn).sampleValid
    have q : point (bottom a n) (qLo (bottom a n)) := by
      simp only [point,bottom,lowerPt,h,if_true,qLo,qHi,and_self]
    rw [total,mass,Finset.sum_range_succ]
    exact (ih (Nat.le_of_succ_le hn)).sum q

theorem ForGroup.total_bound (g : ForGroup k i a) :
    qHi (total a headSize) ≤ 7/2 := by
  rw [(g.point_total headSize le_rfl).2]
  apply le_trans _ g.prof.mass
  apply Finset.sum_le_sum
  intro j hj
  have h := g.terms j (Finset.mem_range.mp hj)
  have e : qLo (bottom a j) = qLo (sample a j) := by
    simp only [qLo,bottom,lowerPt,h.sampleValid,if_true]
  rw [e]
  exact h.small

private theorem floor_cap (k : ℕ) : 7/2 ≤ qLo (sub (inverseCap k) one) := by
  have lb : 7*unit ≤ 2*(sub (inverseCap k) one).lo := by
    unfold inverseCap
    split <;> decide
  rw [qLo,div_le_div_iff₀ (by norm_num) unit_pos,mul_comm _ (2:ℚ)]
  exact_mod_cast lb

private theorem difference_nn {v w : I} (h : qHi w ≤ qLo v) :
    0 ≤ (sub v w).lo := by
  have e := Int.cast_le.mp ((div_le_div_iff_of_pos_right unit_pos).mp h)
  unfold sub add
  split
  · change 0 ≤ v.lo + -w.hi
    omega
  · exact (by decide : (0:ℤ) ≤ 1)

private theorem prod_nn {v w : I} (a : 0≤v.lo) (b : 0≤w.lo) :
    0≤(mul v w).lo := by
  unfold mul
  split
  · exact (by decide : (0:ℤ) ≤ 1)
  · simp only [if_pos a,if_pos b]
    exact Int.ediv_nonneg (Int.mul_nonneg a b) I.int_unit_pos.le

private theorem power_nn {v : I} (h : 0≤v.lo) (u : k=3 ∨ k=4) :
    0≤(powI v (k-2)).lo := by
  have z : 0≤one.lo := by decide
  rcases u with rfl|rfl
  · rw [show powI v (3-2) = mul one v by
      simp [powI,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
        show Nat.log2 1=0 by decide,List.range'_succ,List.forIn_cons]]
    exact prod_nn z h
  · rw [show powI v (4-2) = mul one (mul v v) by
      simp [powI,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
        Nat.log2_two,List.range'_succ,List.forIn_cons]]
    exact prod_nn z (prod_nn h h)

private theorem half_nn {v : I} (h : 0≤v.lo) : 0≤(overNat v 2).lo := by
  unfold overNat
  split
  · exact Int.ediv_nonneg h (Int.natCast_nonneg _)
  · exact (by decide : (0:ℤ) ≤ 1)

def last (k : ℕ) (a : Box) := top k a (headSize-1)
def tail (k : ℕ) (a : Box) :=
  overNat (mul (powI (last k a) (k-2)) (sub (sub (inverseCap k) one) (total a headSize))) 2

theorem ForGroup.tailNN (g : ForGroup k i a) (v : Valid k) : 0≤(tail k a).lo := by
  have lt : headSize-1<headSize := by decide
  have high := (g.terms _ lt).top_nonneg g.prof lt
  exact half_nn (prod_nn (power_nn high v.small)
    (difference_nn (g.total_bound.trans (floor_cap k))))

theorem ForGroup.tailBound (g : ForGroup k i a) :
    qEncloses (tail k a)
      (qHi (last k a) ^ (k-2) / 2 * (groupCap k - 1 - mass a headSize)) := by
  have lt : headSize-1<headSize := by decide
  have gu := (g.terms _ lt).guards g.prof lt
  simp only [headOK,Bool.and_eq_true] at gu
  have hi : ok (last k a)=true := q_valid (q_upper gu.1.1.2)
  have power := q_pow (q_highest hi) (k-2)
  have diff := q_sub (q_sub (q_cap k) q_one) (g.point_total headSize le_rfl).included
  have e := q_div (q_mul power diff) (by decide : 0 < (2:ℕ))
  rw [Nat.cast_ofNat,mul_div_right_comm] at e
  exact e

end TrackPanels

