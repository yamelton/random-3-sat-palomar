module
public import ThreeSat.Thin.Action
import all ThreeSat.Thin.Action
@[expose] public section


/-! Generating the Gram matrix of the calibrated part.
A summation of a negative binomial series gives the response in
the second stability estimate exactly. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
open scoped BigOperators

def polynomial (L : ℕ) (u : Vec) (t : ℝ) := ∑ k ∈ range L, u k * t^k

def cone (L : ℕ) (u : Vec) (M : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, polynomial L u t ≤ M * g t

theorem cone_mass {L : ℕ} {u : Vec} (hu : ∀ i < L, 0 ≤ u i) :
    cone L u (∑ i ∈ range L, u i) := by
  intro t ht
  have he := sub_pos.mpr (Stability.mul_mem ⟨a_pos.le,a_lt_one⟩ ht).2
  have hg : 1 ≤ g t := (one_le_div he).mpr (sub_le_self _ (mul_nonneg a_pos.le ht.1))
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((pow_le_one₀ ht.1 ht.2).trans hg) (hu i (mem_range.mp hi))

def base (z : Joint) (t : ℝ) := 1-z.2.2.val + z.2.2.val*(t*z.1.val)
def pref (z : Joint) (t : ℝ) :=
  z.1.val*free (U z.2) (W z.2)/(1-W z.2*(t*z.1.val))

variable {t M : ℝ} {u : Vec} {L : ℕ}

theorem point_ok (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) : t*z.1.val ∈ Ico (0:ℝ) 1 := by
  rw [mul_comm]
  exact Stability.mul_mem z.1.2 ht

theorem base_ok (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) : base z t ∈ Icc (0:ℝ) 1 :=
  ⟨add_nonneg (sub_nonneg.mpr z.2.2.2.2)
    (mul_nonneg z.2.2.2.1.le (point_ok ht z).1),
    (add_le_add_right (mul_le_of_le_one_right z.2.2.2.1.le (point_ok ht z).2.le)
      (1-z.2.2.val)).trans_eq (sub_add_cancel _ _)⟩

theorem pref_nn (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) : 0 ≤ pref z t :=
  div_nonneg (mul_nonneg z.1.2.1 (legal z.2).free_pos.le)
    ((legal z.2).swap.denom (point_ok ht z)).le

theorem bden (z : Joint) (t : ℝ) :
    1-(1-z.2.1.val)*base z t =
      Stability.norm z.2.1 z.2.2*(1-W z.2*(t*z.1.val)) := by
  unfold base W root
  rw [Stability.norm_comm z.2.2.val z.2.1.val]
  field_simp [(Stability.norm_pos z.2.1.2 z.2.2.2).ne']
  unfold Stability.norm
  ring

theorem argument (t : ℝ) (z : Joint) :
    z.2.1.val*base z t/(1-(1-z.2.1.val)*base z t) = plus z t := by
  rw [bden,plus,inc,div_mul_eq_div_div]
  congr 1
  unfold U W
  rw [free_eq z.2.1.2 z.2.2.2]
  unfold root base
  ring

theorem pref_eq (z : Joint) (t : ℝ) :
    z.1.val*z.2.1.val*z.2.2.val/(1-(1-z.2.1.val)*base z t) = pref z t := by
  rw [bden,pref,U,W,free_eq z.2.1.2 z.2.2.2,div_mul_eq_div_div]
  ring

theorem gen_sum (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) (k : ℕ) :
    HasSum (fun l => z.1.val*z.2.1.val*z.2.2.val *
      (B z.2.1.val l k * base z t^l)) (pref z t * plus z t ^ k) := by
  convert (B_series z.2.1.2 (base_ok ht z) k).mul_left (z.1.val*z.2.1.val*z.2.2.val) using 1
  rw [← argument t,← pref_eq,div_pow,pow_succ,div_mul_eq_div_div]
  ring

def evaluated (L : ℕ) (u : Vec) (t : ℝ) (z : Joint) :=
  ∑ j ∈ range L, (z.1.val^(j+1) * ∑ l ∈ range L,
    (∑ k ∈ range L, z.2.1.val*B z.2.1.val l k*u k) * (z.2.2.val * B z.2.2.val l j)) * t^j

theorem rearrange (L : ℕ) (u : Vec) (t : ℝ) (z : Joint) :
    evaluated L u t z =
    ∑ k ∈ range L, u k * ∑ l ∈ range L, z.1.val*z.2.1.val*z.2.2.val *
      (B z.2.1.val l k * base z t ^ l) := by
  let v := z.1.val
  let b := z.2.2.val
  have he (l : ℕ) (hl : l < L) :
      ∑ j ∈ range L, B b l j * (t*v)^j = base z t ^ l := by
    rw [truncate _ hl,B_gen]
    rfl
  unfold evaluated
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← he l (mem_range.mp hl)]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [v,b,pow_succ,mul_pow]
  ring

theorem poly_point (hu : ∀ i < L, 0 ≤ u i) (h : cone L u M)
    (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) :
    evaluated L u t z ≤ M * Data.pointJ t z := by
  rw [rearrange]
  have hs : ∑ k ∈ range L, u k * ∑ l ∈ range L, z.1.val*z.2.1.val*z.2.2.val *
      (B z.2.1.val l k * base z t ^ l) ≤
      pref z t * polynomial L u (plus z t) := by
    rw [polynomial,mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mul_left_comm (pref z t)]
    apply mul_le_mul_of_nonneg_left _ (hu _ (mem_range.mp hk))
    exact sum_le_hasSum _ (fun l _ =>
      mul_nonneg (mul_nonneg (mul_nonneg z.1.2.1 z.2.1.2.1.le) z.2.2.2.1.le)
        (mul_nonneg (B_nn (Ioc_subset_Icc_self z.2.1.2) _ _)
          (pow_nonneg (base_ok ht z).1 _))) (gen_sum ht z k)
  have he := h (plus z t) (Ico_subset_Icc_self ((legal z.2).inc_range (point_ok ht z)))
  refine hs.trans ((mul_le_mul_of_nonneg_left he (pref_nn ht z)).trans_eq ?_)
  rw [mul_left_comm]
  rfl

end ThreeSat.Thin
