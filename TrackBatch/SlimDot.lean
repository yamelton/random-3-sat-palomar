module
public import TrackBatch.Lanes
import all TrackBatch.Lanes
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section


/-! A sharper coefficient bound uses the l¹ norm of one packed word
and an l∞ bound on the other. It permits exact contraction with a
64-bit radix for thousands of terms with unequal magnitudes. -/
namespace TrackBatch.Slim
open Radix Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

private theorem geom_lt (b k : Nat) (hb : 0 < b) :
    (b-1) * (∑ i ∈ range k, b^i) < b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,pow_succ']
    refine lt_of_lt_of_eq (Nat.add_lt_add_right ih _) ?_
    rw [add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hb]

private theorem lower_estimate {n i B b : Nat} {g : Nat → Nat}
    (hi : i < n) (hg : ∀ j < n, g j ≤ B) :
    (∑ j ∈ range n, if i < j then g j * b ^ (i + (n-1-j)) else 0)
      ≤ B * (∑ k ∈ range (n-1), b^k) := by
  let m := n-1-i
  let f := fun j => if i < j then g j * b ^ (i + (n-1-j)) else 0
  have he : n = i+1+m := by unfold m;omega
  have h₀ : (∑ j ∈ range (i+1), f j) = 0 := by
    exact sum_eq_zero fun j hj => by
      have := mem_range.mp hj
      simp only [f,if_neg (by omega : ¬ i < j)]
  change (∑ j ∈ range n, f j) ≤ _
  conv_lhs => rw [he,sum_range_add,h₀,zero_add]
  rw [← sum_range_reflect (fun k => b^k) (n-1), mul_sum]
  refine le_trans (b:=∑ j ∈ range m, B*b^(n-1-1-j)) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro j hj
  have hu := mem_range.mp hj
  unfold m at hu
  simp only [f,if_pos (show i < i+1+j by omega)]
  rw [show i+(n-1-(i+1+j)) = n-1-1-j by omega]
  exact Nat.mul_le_mul_right _ (hg _ (by omega))

theorem raw_sum {w n B : Nat} {f g : Nat → Nat}
    (hn : 0 < n) (hw : (∑ i ∈ range n, f i)*B < base w)
    (hg : ∀ i < n, g i ≤ B) :
    raw w n (forward w n f) (backward w n g) = ∑ i ∈ range n, f i * g i := by
  let b := base w
  have hb : 0 < b := Nat.pow_pos (by decide)
  let upper := fun i j => if j < i then f i * g j * b ^ (i-1-j) else 0
  let lower := fun i j => if i < j then f i * g j * b ^ (i + (n-1-j)) else 0
  let lo := ∑ i ∈ range n, ∑ j ∈ range n, lower i j
  let hi := ∑ i ∈ range n, ∑ j ∈ range n, upper i j
  let target := ∑ i ∈ range n, f i * g i
  have factor : forward w n f * backward w n g =
      lo + target*b^(n-1) + hi*b*b^(n-1) := by
    have diag : target = ∑ i ∈ range n, ∑ j ∈ range n,
        if i = j then f i * g j else 0 := by
      exact sum_congr rfl fun i h => by simp [h]
    rw [diag]
    unfold forward backward lo hi
    rw [sum_mul_sum]
    simp only [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi' => sum_congr rfl fun j hj' => ?_
    have hj := mem_range.mp hj'
    unfold lower upper
    change f i * b ^ i * (g j * b ^ (n-1-j)) = _
    rw [mul_mul_mul_comm, ← pow_add]
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · simp [hij, Nat.ne_of_lt hij, Nat.not_lt_of_ge (Nat.le_of_lt hij)]
    · subst j
      rw [show i + (n-1-i) = n-1 by omega]
      simp
    · rw [show i + (n-1-j) = (i-1-j) + 1 + (n-1) by omega, pow_add, pow_succ]
      simp [hij, (Nat.ne_of_lt hij).symm, Nat.not_lt_of_ge (Nat.le_of_lt hij), mul_assoc]
  have small : lo < b^(n-1) := by
    let d := ∑ k ∈ range (n-1), b^k
    have bound (i : Nat) (hi : i ∈ range n) :
        (∑ j ∈ range n, lower i j) ≤ f i * (B*d) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (lower_estimate (b:=b) (mem_range.mp hi) hg))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun j _ => by simp [lower,mul_ite,mul_assoc])
    calc
      lo ≤ ∑ i ∈ range n, f i * (B*d) := sum_le_sum bound
      _ = (∑ i ∈ range n, f i) * B * d := by rw [← sum_mul,mul_assoc]
      _ ≤ (b-1)*d := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hw)
      _ < b^(n-1) := geom_lt _ _ hb
  have htarget : target < b := by
    refine lt_of_le_of_lt ?_ hw
    rw [sum_mul]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hg i (mem_range.mp hi))
  change ((forward w n f * backward w n g) >>> (w*(n-1))) &&& (2^w-1) = _
  rw [factor, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  change ((lo+target*b^(n-1)+hi*b*b^(n-1))/b^(n-1)) % b = target
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.add_mul_div_right _ _ (Nat.pow_pos hb),
      Nat.div_eq_of_lt small,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt htarget]

theorem raw_back {w n B : Nat} {f g : Nat → Nat}
    (hn : 0 < n) (hw : (∑ i ∈ range n, f i)*B < base w)
    (hg : ∀ i < n, g i ≤ B) :
    raw w n (backward w n f) (forward w n g) = ∑ i ∈ range n, f i * g i := by
  let x := fun i => f (n-1-i)
  let y := fun i => g (n-1-i)
  have he : forward w n x = backward w n f := by
    have h := sum_range_reflect (fun i => f i * base w ^ (n-1-i)) n
    exact (sum_congr rfl (fun i hi => by
      have := mem_range.mp hi
      simp only [x,show n-1-(n-1-i) = i by omega])).trans h
  have hf : backward w n y = forward w n g :=
    sum_range_reflect (fun i => g i * base w ^ i) n
  have hm : (∑ i ∈ range n, x i) * B < base w := by
    unfold x
    rw [sum_range_reflect]
    exact hw
  rw [← he,← hf,raw_sum hn hm (fun i hi => hg _ (by omega))]
  exact sum_range_reflect (fun i => f i * g i) n

end TrackBatch.Slim
