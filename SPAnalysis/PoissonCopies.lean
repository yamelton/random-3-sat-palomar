module
public import SPAnalysis.RadialCopies
import all SPAnalysis.RadialCopies
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal Topology

namespace SurveyPropagation.Fourier

def fieldMomentCopy (period : ℝ) (r N : ℕ) (j : ℤ) (ab : Factor × Factor) :=
  truncatedSpatialMoment (fieldDifference ab+period*j) (fieldAmplitude ab.1 ab.2) r N

/-- For the actual SP update, the central copy is the truncated moment
minus one half. Its error uses exactly the printed mode budget. -/
theorem central_moment_copy (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (period : ℝ) (r N : ℕ) :
    |moment (update k hk α x) r-1/2-
      ∫ ab, fieldMomentCopy period r N 0 ab ∂(fields k hk α x : Measure (Factor × Factor))| ≤
      4*(Real.sqrt (1/2))^N*damping (countRate k α) (productLaw (k-1) (by omega) x) N 0 := by
  let ν := (signLaw (countRate k α) (productLaw (k-1) (by omega) x) : Measure Factor)
  let μ := ν.prod ν
  let p (ab : Factor × Factor) := (radialPartial ab.1 ab.2 r N).re
  have pi' : Integrable p μ := partial_integrable μ r N
  have pr : Integrable (fun ab : Factor × Factor => p ab.swap) μ := pi'.swap
  have change_copy (ab : Factor × Factor) : fieldMomentCopy period r N 0 ab=(p ab+p ab.swap-1)/2 := by
    simp only [fieldMomentCopy,Int.cast_zero,mul_zero,add_zero]
    exact physical_spatial_moment ab.1 ab.2 r N
  have center : (∫ ab, fieldMomentCopy period r N 0 ab ∂μ)=(∫ ab, p ab ∂μ)-1/2 := by
    simp_rw [change_copy]
    have swap : (∫ ab, p ab.swap ∂μ) = ∫ ab, p ab ∂μ :=
      integral_prod_swap (μ:=ν) (ν:=ν) p
    rw [integral_div,integral_sub (f:=fun ab => p ab+p ab.swap) (g:=fun _=>(1:ℝ))
      (pi'.add pr) (integrable_const _),integral_add pi' pr,swap,
      integral_const,measureReal_univ_eq_one,one_smul]
    ring
  change |moment (update k hk α x) r - 1/2 - ∫ ab, fieldMomentCopy period r N 0 ab ∂μ| ≤ _
  rw [center,sub_sub_sub_cancel_right]
  exact expected_root_radial_tail k hk α x r N

/-- The translated copies of the actual field-dependent spatial expansion.
At period 32π this gives the moment alias budget printed in the paper.
The Fourier identification of the periodic sum is a separate step. -/
theorem field_moment_copies (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) {period : ℝ}
    (positive : 0<period) (r N : ℕ) (hr : 0<r) :
    let μ := (Response.pairLaw ρ w : Measure (Factor × Factor))
    let err (ab : Factor × Factor) := (∑' j : ℤ, fieldMomentCopy period r N j ab)-
      fieldMomentCopy period r N 0 ab
    Integrable err μ ∧ |∫ ab, err ab ∂μ| ≤
      4*((r:ℝ)/2+7)*(∫ ab, Real.cosh (fieldDifference ab) ∂μ)/(Real.exp (period/2)-1) := by
  dsimp only
  let μ := (Response.pairLaw ρ w : Measure (Factor × Factor))
  let D := Real.exp (period/2)-1
  let C := (r:ℝ)/2+7
  let copy := fieldMomentCopy period r N
  let F (ab : Factor × Factor) := Real.cosh (fieldDifference ab)
  let err (ab : Factor × Factor) := (∑' j : ℤ, copy j ab)-copy 0 ab
  have d0 : 0 < D := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos positive))
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have fm (j : ℤ) : Measurable (copy j) := by
    have md : Measurable fieldDifference :=
      (measurable_subtype_coe.comp measurable_fst).log.sub (measurable_subtype_coe.comp measurable_snd).log
    have ma : Measurable fun ab : Factor × Factor => fieldAmplitude ab.1 ab.2 :=
      ((measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)).sqrt
    let input (ab : Factor × Factor) : ℝ × ℝ :=
      (fieldDifference ab+period*(j:ℝ),fieldAmplitude ab.1 ab.2)
    have ms : Measurable fun ab : Factor × Factor => fieldDifference ab+period*(j:ℝ) :=
      md.add_const _
    have m : Measurable input := ms.prodMk ma
    change Measurable ((fun p : ℝ × ℝ => truncatedSpatialMoment p.1 p.2 r N) ∘ input)
    exact (measurable_spatial_moment r N).comp m
  have values (ab : Factor × Factor) : Summable (fun j : ℤ => copy j ab) ∧
      |err ab| ≤ 2*C*Real.exp (|fieldDifference ab|/2)/D := by
    have nonneg : 0≤fieldAmplitude ab.1 ab.2 := Real.sqrt_nonneg _
    have cap : fieldAmplitude ab.1 ab.2 ≤ 1 := by
      simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
    simpa only [err,copy,fieldMomentCopy,Int.cast_zero,mul_zero,add_zero] using
      spatial_moment_copies nonneg cap positive r N hr (fieldDifference ab)
  have em : Measurable err := by
    apply Measurable.sub _ (fm 0)
    apply measurable_of_tendsto_metrizable' (f := fun s : Finset ℤ => fun ab => ∑ j ∈ s, copy j ab) atTop
    · intro s; exact Finset.measurable_sum _ (fun j _ => fm j)
    · exact tendsto_pi_nhds.mpr (fun ab => (values ab).1.hasSum)
  have bound (ab : Factor × Factor) : |err ab| ≤ (4*C/D)*F ab := by
    refine (values ab).2.trans ?_
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_abs_half_le (fieldDifference ab)) (mul_nonneg (show (0:ℝ)≤2 by norm_num) c0)) d0.le
    exact h.trans_eq (by dsimp only [F]; ring)
  have fi : Integrable F μ := (field_cosh_mean ρ w hw).1
  have major := fi.const_mul (4*C/D)
  have ei : Integrable err μ := major.mono' em.aestronglyMeasurable (ae_of_all μ bound)
  refine ⟨ei,?_⟩
  have h := norm_integral_le_of_norm_le (f:=err) major (ae_of_all μ bound)
  rw [integral_const_mul] at h
  exact h.trans_eq (by change 4*C/D*(∫ ab, F ab ∂μ) = 4*C*(∫ ab, F ab ∂μ)/D; ring)

end SurveyPropagation.Fourier
