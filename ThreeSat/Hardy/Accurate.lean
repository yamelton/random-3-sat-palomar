module
public import ThreeSat.Hardy.Tensor
import all ThreeSat.Hardy.Tensor
public import ThreeSat.Reference.Value
import all ThreeSat.Reference.Value
@[expose] public section


/-! The quadrature at the trial density controls bounded analytic
tests of the actual sign distribution. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Hardy

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section


open ThreeSat.Reference

variable {μ ν : Measure Msg} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {M : ℝ}

theorem rate_test (ν : Measure Msg) [IsProbabilityMeasure ν] (hf : Test f M) (hM : 0 < M)
    (r s : ℝ≥0) :
    |(∫ x : Factor, f x.val ∂fieldsAt r ν)-(∫ x : Factor, f x.val ∂fieldsAt s ν)| ≤
      2*M*|(r:ℝ)-s| := by
  let g (x : Factor) := (f x.val+M)/(2*M)
  have he (x : Factor) := abs_le.mp (hf.bound (Ioc_subset_Icc_self x.2))
  have hg (x : Factor) : g x ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [(he x).1]) (by positivity),
      (div_le_one (by positivity : 0 < 2*M)).mpr (by linarith only [(he x).2])⟩
  have hh (r : ℝ≥0) : (∫ x, g x ∂fieldsAt r ν) =
      ((∫ x : Factor, f x.val ∂fieldsAt r ν)+M)/(2*M) :=
    (((Mean.of_int (bounded (μ:=fieldsAt r ν) hf.meas (fun x =>
      hf.bound (Ioc_subset_Icc_self x.2)))).add (Mean.const _ M)).div _).eq
  have hd := change_rate ν r s (f:=g) ((hf.meas.add_const _).div_const _) hg
  rw [hh,hh,← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (by positivity : 0 < 2*M),
    div_le_iff₀ (by positivity),mul_comm] at hd
  exact hd

theorem accurate {r : ℝ≥0} (hr : |(r:ℝ)-(freq:ℝ)| ≤ 5/10^21)
    (h : Near μ ν (3/10^11)) (hμ : Finite μ) (hν : Finite ν) (ha : Realizes ν atoms) :
    Reference.Accurate (fieldsAt r μ) coarse (22/10^11) := by
  intro g M hg hM
  refine (abs_sub_le _ (∫ x : Factor, g x.val ∂fieldsAt freq μ) _).trans ?_
  have hi := (rate_test μ hg hM r freq).trans (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ 2*M))
  have hu := (poisson h hμ hν (by norm_num) hg freq).trans
    (mul_le_mul_of_nonneg_right intensity_range.2 (by positivity : (0:ℝ) ≤ 3/10^11*M))
  have ht := coarse_accurate ha hg hM
  have hw := (abs_sub_le (∫ x : Factor, g x.val ∂fieldsAt freq μ)
    (∫ x : Factor, g x.val ∂fieldsAt freq ν) (average den coarse g)).trans (add_le_add hu ht)
  exact (add_le_add hi hw).trans (by linarith)

end
end ThreeSat.Hardy

