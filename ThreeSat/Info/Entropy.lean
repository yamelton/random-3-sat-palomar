module
public import ThreeSat.MeanSeries
import all ThreeSat.MeanSeries
@[expose] public section


/-!
Use complementary probabilities to work with a nonnegative entropy
series, including at the boundary of the posterior simplex. The index j
corresponds to n = j + 2.
-/

open MeasureTheory Set Real Finset Filter Topology
noncomputable section

namespace ThreeSat.Info

def weight (j : ℕ) : ℝ := 1/((j+1:ℝ)*(j+2:ℝ))
def ent (y : ℝ) : ℝ := -((1-y)*log (1-y))
def fee (y : ℝ) (j : ℕ) := weight j * (y - y^(j+2))

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

theorem fee_nonneg {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (j : ℕ) : 0 ≤ fee y j :=
  mul_nonneg (weight_pos j).le (sub_nonneg.mpr (by
    simpa using pow_le_pow_of_le_one hy.1 hy.2 (show 1 ≤ j+2 by omega)))

theorem weight_diff (j : ℕ) : weight j = 1/(j+1:ℝ)-1/((j:ℝ)+1+1) := by
  unfold weight
  field_simp
  ring

theorem weight_sum : HasSum weight 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => (weight_pos j).le) 1).mpr
  have he (n : ℕ) : ∑ i ∈ range n, weight i = 1 - 1/(n+1:ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,ih,weight_diff,Nat.cast_succ]
      ring
  simp_rw [he]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem ent_sum {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : HasSum (fee y) (ent y) := by
  rcases hy.2.eq_or_lt with h|h
  · subst y
    rw [show fee 1 = fun _ => 0 by funext j; simp [fee],show ent 1 = 0 by simp [ent]]
    exact hasSum_zero
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hy.1).trans_lt h)
  have he := (weight_sum.mul_right y).sub ((hl.mul_left y).sub
    ((hasSum_nat_add_iff' 1).mpr hl))
  simp only [sum_range_one,Nat.cast_zero,zero_add,div_one,pow_one,Nat.cast_add,
    Nat.cast_one,one_mul] at he
  convert he using 1
  · funext j
    rw [fee,weight_diff,show j+2 = j+1+1 by omega,pow_succ _ (j+1)]
    ring
  · unfold ent
    ring

theorem ent_bounds {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ent y ∈ Icc (0:ℝ) 1 := by
  refine ⟨(ent_sum hy).nonneg (fee_nonneg hy),hasSum_le ?_ (ent_sum hy) weight_sum⟩
  intro j
  exact mul_le_of_le_one_right (weight_pos _).le
    ((sub_le_self _ (pow_nonneg hy.1 _)).trans hy.2)

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable ι]

theorem positive_sum {f : ι → Ω → ℝ} {a : ι → ℝ} {g : Ω → ℝ}
    (h : ∀ i, Mean μ (f i) (a i))
    (hf : ∀ i x, 0 ≤ f i x) (hi : Integrable g μ)
    (hs : ∀ x, HasSum (fun i => f i x) (g x)) : HasSum a (∫ x, g x ∂μ) := by
  have he : Integrable (fun x => ∑' i, f i x) μ := by
    simp_rw [fun x => (hs x).tsum_eq]
    exact hi
  have hp := hasSum_integral_of_dominated_convergence f
    (fun i => (h i).integrable.aestronglyMeasurable)
    (fun i => ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf i x)])
    (ae_of_all _ fun x => (hs x).summable) he (ae_of_all _ hs)
  exact hp.congr_fun (fun i => (h i).eq.symm)

end ThreeSat.Info
