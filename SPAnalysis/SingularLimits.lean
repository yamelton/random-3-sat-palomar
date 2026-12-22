module
public import SPAnalysis.ZeroCoefficient
import all SPAnalysis.ZeroCoefficient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

private theorem density_two_origin : density 2 0=1/Real.pi := by
  have h : node 2 0=1 := by apply Complex.ext <;> norm_num [node]
  simp [density,h,Complex.Gamma_one,Nat.factorial]; ring

theorem recurrence0 (t : ℝ) (ht : t ≠ 0) : density 0 t*t^2=2*density 2 t := by
  have nz : node 0 t ≠ 0 := by intro h; exact ht (by simpa [node] using congrArg Complex.im h)
  have st := density_step 0 t nz
  norm_num at st
  linarith only [st]

theorem zero_moment_node (r : ℕ) :
    Tendsto (fun t : ℝ => density 0 t*(coefficient (node 0 t) (r+1)).re) (𝓝[≠] 0)
      (𝓝 (-2*(∑ i ∈ Finset.range r, ((i:ℝ)+1)⁻¹)/(Real.pi*((r:ℝ)+1)))) := by
  let P := (zeroPolynomials r).1
  have eqn : (fun t : ℝ => density 0 t*(coefficient (node 0 t) (r+1)).re) =ᶠ[𝓝[≠] 0]
      fun t => 2*density 2 t*P.eval t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t≠0 at ht
    rw [zero_coefficient]; dsimp only; rw [←mul_assoc,recurrence0 t ht]
  have hc : Continuous (fun t : ℝ => 2*density 2 t*P.eval t) := (continuous_const.mul (density_continuous 2 (by decide))).mul P.continuous
  have h := ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr' eqn.symm
  change Tendsto _ _ (𝓝 (2*density 2 0*P.eval 0)) at h
  convert h using 2
  rw [density_two_origin,show P.eval 0=_ from (zero_polynomial_at_origin r).1]
  rw [div_mul_eq_div_div]; ring

private def regularY (t : ℝ) (p : Message) := (logCost p)^2*(Real.sinc (t*logCost p/2))^2

theorem sinc_cos (t y : ℝ) :
    Real.cos (t*y)-1 = -(t^2/2)*(y^2*(Real.sinc (t*y/2))^2) := by
  let v := t*y/2
  have s : v*Real.sinc v=Real.sin v := by
    by_cases h : v=0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h]; field_simp
  have c := Real.cos_two_mul v
  have trig := Real.sin_sq_add_cos_sq v
  have vv : 2*v=t*y := by unfold v; ring
  rw [vv] at c
  change _= -(t^2/2)*(y^2*(Real.sinc v)^2)
  calc
    _ = -2*(Real.sin v)^2 := by linarith only [c,trig]
    _ = _ := by rw [←s]; dsimp [v]; ring

private theorem regular_limit (w : Law) (hw : finiteInverse w) :
    Tendsto (fun t : ℝ => ∫ p, regularY t p ∂(w : Measure Message)) (𝓝 0)
      (𝓝 (∫ p, (logCost p)^2 ∂(w : Measure Message))) := by
  have sqi : Integrable (fun p : Message => (logCost p)^2) (w : Measure Message) := by
    apply (hw.const_mul 2).mono' (show Measurable (fun p : Message => (logCost p)^2) by unfold logCost; fun_prop).aestronglyMeasurable
    apply ae_of_all; intro p
    have h := Real.quadratic_le_exp_of_nonneg (logCost_nonneg p)
    have he : Real.exp (logCost p)=(1-(p:ℝ))⁻¹ := by rw [logCost,Real.exp_neg,Real.exp_log (sub_pos.mpr p.2.2)]
    rw [he] at h; rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith only [h,logCost_nonneg p]
  have m (t : ℝ) : Measurable (regularY t) := by
    unfold regularY logCost
    have s := Real.continuous_sinc.measurable
    fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun p => (logCost p)^2) (Eventually.of_forall fun t => (m t).aestronglyMeasurable) ?_ sqi ?_
  · apply Eventually.of_forall; intro t; apply ae_of_all; intro p
    dsimp only [regularY]; rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _))
  · apply ae_of_all; intro p
    have hc : Continuous (fun t : ℝ => regularY t p) := by unfold regularY; fun_prop
    simpa [regularY] using (hc.continuousAt (x := 0)).tendsto

private theorem damping_regular (ρ : ℝ≥0) (w : Law) (t : ℝ) :
    damping ρ w 0 t=Real.exp (t^2*(-(ρ:ℝ)*(∫ p, regularY t p ∂(w : Measure Message)))) := by
  have mi : Integrable (mark (node 0 t)) (w : Measure Message) := by
    apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono'
      (show Measurable (mark (node 0 t)) by unfold mark; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun p => norm_mode_le_one (z := node 0 t) (by norm_num [node])
      (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)
  have v (p : Message) : (mark (node 0 t) p).re-1= -(t^2/2)*regularY t p := by
    rw [show (mark (node 0 t) p).re=Real.cos (t*logCost p) by simp [mark,node,logCost,Complex.exp_re,Complex.mul_re,Complex.mul_im]]
    exact sinc_cos t _
  have sub := integral_sub mi.re (integrable_const (μ := (w : Measure Message)) (1:ℝ))
  change (∫ p, (mark (node 0 t) p).re-1 ∂(w : Measure Message))=_ at sub
  simp_rw [v] at sub
  rw [integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,integral_re mi] at sub
  unfold damping; congr 1; linear_combination -(2*(ρ:ℝ))*sub

theorem zero_site_node (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    Tendsto (fun t : ℝ => siteSpectrum ρ w 0 t) (𝓝[≠] 0)
      (𝓝 (-(2*(ρ:ℝ))*(∫ p, (logCost p)^2 ∂(w : Measure Message))/Real.pi)) := by
  let A (t : ℝ) := -(ρ:ℝ)*(∫ p, regularY t p ∂(w : Measure Message))
  let L := -(ρ:ℝ)*(∫ p, (logCost p)^2 ∂(w : Measure Message))
  have ha : Tendsto A (𝓝 0) (𝓝 L) := (regular_limit w hw).const_mul _
  have hb : Tendsto (fun t : ℝ => t^2*A t) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).pow 2).mul ha
  have slope : Tendsto (fun t : ℝ => dslope Real.exp 0 (t^2*A t)) (𝓝 0) (𝓝 1) := by
    simpa [dslope_same,Real.deriv_exp] using
      ((continuousAt_dslope_same.mpr Real.differentiableAt_exp).tendsto.comp hb)
  have eqn : (fun t : ℝ => siteSpectrum ρ w 0 t) =ᶠ[𝓝[≠] 0]
      fun t => 2*density 2 t*A t*dslope Real.exp 0 (t^2*A t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t≠0 at ht
    have se := sub_smul_dslope Real.exp 0 (t^2*A t)
    simp only [sub_zero,smul_eq_mul,Real.exp_zero] at se
    simp only [siteSpectrum,if_true,damping_regular]
    change density 0 t*(Real.exp (t^2*A t)-1)=_
    rw [←se,←recurrence0 t ht]; ring
  have h := (((density_continuous 2 (by decide)).continuousAt.tendsto.const_mul 2).mul ha).mul slope
  rw [density_two_origin] at h
  convert (h.mono_left nhdsWithin_le_nhds).congr' eqn.symm using 1
  unfold L; ring

end SurveyPropagation.Fourier
