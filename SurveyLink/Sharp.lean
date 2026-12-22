module
public import SurveyLink.Probe
import all SurveyLink.Probe
@[expose] public section


/-! Locating the zero to within 3.25 × 10⁻²¹ from the trial alone. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


open OAI.FixedClauseThreshold

theorem slope_lower {t : ℝ} (ht : t ∈ Icc lowerEndpoint threeSharperDensity) :
    1/13 ≤ clauseSlope 3 (by decide) (family t) := by
  obtain ⟨hl,hu⟩ := ht
  norm_num [lowerEndpoint,threeSharperDensity] at hl hu
  have hc := (panel_mem (s:=t) (by linarith) (by linarith)).1
  have hf := clause_series 3 (by decide) (family t) (smallCarrier_cap hc).1
  refine le_trans ?_ ((mean_pow_le_slope _ _ hf.summable).trans hf.tsum_eq.le)
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (first_two hc).1.1 3)

theorem slope_bound (x : ℝ) (hx : x ∈ Icc lowerEndpoint threeSharperDensity)
    (y : ℝ) (hy : y ∈ Icc lowerEndpoint threeSharperDensity) (hxy : x ≤ y) :
    (1/13)*(y-x) ≤ G y-G x := by
  obtain ⟨n,P,cover⟩ := families 3 (by decide)
  have hd := derivative_on_density_cover 3 (by decide) P cover family selection
  have hc : ContinuousOn G (Icc lowerEndpoint threeSharperDensity) :=
    fun t ht => ((hd t (interval_inside ht)).mono interval_inside).continuousWithinAt
  have ha (t : ℝ) (ht : t ∈ interior (Icc lowerEndpoint threeSharperDensity)) :
      HasDerivAt G (clauseSlope 3 (by decide) (family t)) t :=
    (hd t (interval_inside (interior_subset ht))).hasDerivAt
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp ht) interval_inside)
  have hh : DifferentiableOn ℝ G (interior (Icc lowerEndpoint threeSharperDensity)) :=
    fun t ht => (ha t ht).differentiableAt.differentiableWithinAt
  exact (convex_Icc ..).mul_sub_le_image_sub_of_le_deriv hc hh
    (fun t ht => by rw [(ha t ht).deriv]; exact slope_lower (interior_subset ht)) x hx y hy hxy

theorem sharp : |rSP - 426678429402444381061/10^20| ≤ 325/10^23 := by
  have h₀ : G rSP = 0 := score_zero
  have h₁ := abs_le.mp pivot_score
  have hx : pivot ∈ Icc lowerEndpoint threeSharperDensity := by
    norm_num [pivot,Reference.center,lowerEndpoint,threeSharperDensity,mem_Icc]
  have hy : rSP ∈ Icc lowerEndpoint threeSharperDensity := ⟨bracket_rSP.1.le,bracket_rSP.2.le⟩
  change |rSP-pivot| ≤ _
  rcases le_total pivot rSP with hp|hp
  · rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    linarith only [slope_bound _ hx _ hy hp,h₀,h₁.1]
  · rw [abs_of_nonpos (sub_nonpos.mpr hp)]
    linarith only [slope_bound _ hy _ hx hp,h₀,h₁.2]

theorem precise_upper : limitingCenter 3 ≤ 426678429402444381061325/10^23 := by
  linarith only [threshold_le_SP,(abs_le.mp sharp).2]

theorem rate_error : |(rate:ℝ)-(freq:ℝ)| ≤ 5/10^21 := by
  rw [rate_eq,show (freq:ℝ) = 3*(426678429402444381061/10^20)/2 from rfl,abs_le]
  constructor <;> linarith only [(abs_le.mp sharp).1,(abs_le.mp sharp).2]

end ThreeSat.Link

