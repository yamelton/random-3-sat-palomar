module
public import ThreeSat.Mellin.Field
import all ThreeSat.Mellin.Field
@[expose] public section


/-! Quadratic remainders for complex exponentials and integration
when all higher moments vanish. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def rest (z : ℂ) := Complex.exp z - 1 - z
def seriesTerm (n : ℕ) (z : ℂ) := z^(n+2) / ((n+2).factorial:ℂ)

theorem series_sum (z : ℂ) : HasSum (fun n => seriesTerm n z) (rest z) := by
  have he := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp ℂ z)
  simpa [seriesTerm,rest,Complex.exp_eq_exp_ℂ,sum_range_succ,← sub_add_eq_sub_sub] using he

theorem series_norm {z : ℂ} {b : ℝ} (hb : ‖z‖ ≤ b) (n : ℕ) :
    ‖seriesTerm n z‖ ≤ b^n / n.factorial * ‖z‖^2 := by
  rw [seriesTerm,norm_div,norm_pow,Complex.norm_natCast,pow_add,div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg (pow_nonneg ((norm_nonneg _).trans hb) _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb n) (sq_nonneg _))
    (by positivity) (by exact_mod_cast Nat.factorial_le (show n ≤ n+2 by omega))

theorem real_exp_series (b : ℝ) : HasSum (fun n : ℕ => b^n / n.factorial) (exp b) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ b

theorem rest_bound {z : ℂ} {b : ℝ} (hb : ‖z‖ ≤ b) :
    ‖rest z‖ ≤ exp b * ‖z‖ ^ 2 :=
  (series_sum z).norm_le_of_bounded ((real_exp_series b).mul_right _) (series_norm hb)

variable {S : Type} [MeasurableSpace S] {μ : Measure S} {f : S → ℂ} {b : ℝ}

theorem rest_int (hm : Measurable f) (hi : Integrable (fun z => ‖f z‖^2) μ)
    (hb : ∀ z, ‖f z‖ ≤ b) :
    Integrable (fun z => rest (f z)) μ :=
  (hi.const_mul (exp b)).mono' (Measurable.aestronglyMeasurable (by unfold rest; fun_prop))
    (ae_of_all _ fun z => rest_bound (hb z))

theorem rest_zero (hm : Measurable f) (hi : Integrable (fun z => ‖f z‖^2) μ)
    (hb : ∀ z, ‖f z‖ ≤ b) (hz : ∀ n : ℕ, (∫ z, f z ^ (n+2) ∂μ) = 0) :
    (∫ z, rest (f z) ∂μ) = 0 := by
  let H (n : ℕ) (z : S) := b^n / n.factorial * ‖f z‖^2
  have hh (z : S) : HasSum (fun n => H n z) (exp b * ‖f z‖^2) :=
    (real_exp_series b).mul_right _
  have hx : Integrable (fun z => ∑' n, H n z) μ := by
    simp_rw [fun z => (hh z).tsum_eq]
    exact hi.const_mul _
  have he := hasSum_integral_of_dominated_convergence
    (F := fun n z => seriesTerm n (f z)) H
    (fun n => Measurable.aestronglyMeasurable (by unfold seriesTerm; fun_prop))
    (fun n => ae_of_all _ fun z => series_norm (hb z) n)
    (ae_of_all _ fun z => (hh z).summable) hx (ae_of_all _ fun z => series_sum (f z))
  simp_rw [seriesTerm,integral_div,hz,zero_div] at he
  exact he.unique hasSum_zero

end ThreeSat.Mellin

