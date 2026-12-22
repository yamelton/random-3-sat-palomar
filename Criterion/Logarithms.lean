module
public import ThreeSat.Signed
import all ThreeSat.Signed
public import SurveyLink.Score
import all SurveyLink.Score
public import SPAnalysis.SiteSeries
import all SPAnalysis.SiteSeries
@[expose] public section


/-! Identify the mathlib-only survey update, logarithms, and iteration. -/
open Filter MeasureTheory Set SurveyPropagation
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

theorem pair_eq : pair = @leafProduct 2 (by decide) := by
  ext x
  exact (Fin.prod_univ_two (fun i => (x i : ℝ))).symm

theorem sides_eq {r : ℝ} (hr : 0 ≤ r) (μ : Survey) :
    sides r μ = (fields 3 (by decide) r.toNNReal μ : Measure (Factor × Factor)) := by
  have he : (3*r/2).toNNReal = countRate 3 r.toNNReal := by
    ext
    simp [countRate,Real.coe_toNNReal _ hr,Real.coe_toNNReal _ (by positivity : 0 ≤ 3*r/2)]
  unfold sides
  rw [pair_eq,he]
  rfl

theorem update_eq {r : ℝ} (hr : 0 ≤ r) (μ : Survey) :
    (sides r μ).map output = (update 3 (by decide) r.toNNReal μ : Measure Message) := by
  rw [sides_eq hr]
  rfl

theorem iterates_iff {r : ℝ} (hr : 0 ≤ r) (μ : ℕ → Survey) :
    Iterates r μ ↔ μ = ordinary 3 (by decide) r.toNNReal := by
  constructor
  · intro hm
    funext j
    induction j with
    | zero => exact ProbabilityMeasure.toMeasure_injective hm.1
    | succ j ih =>
      apply ProbabilityMeasure.toMeasure_injective
      rw [hm.2, update_eq hr, ih]
      simp only [ordinary, Function.iterate_succ_apply']
  rintro rfl
  refine ⟨rfl,fun j => ?_⟩
  rw [update_eq hr]
  simp only [ordinary, Function.iterate_succ_apply']

theorem clause_integral (μ : Survey) (hμ : finiteInverse μ) :
    Integrable clauseLog (Measure.pi (fun _ : Fin 3 => (μ : Measure Message))) ∧
    ThreeSat.Link.clauseCost μ =
      -(∫ x, clauseLog x ∂Measure.pi (fun _ : Fin 3 => (μ : Measure Message))) := by
  have h := admissible_of_finiteInverse _ (finiteInverse_productLaw 3 (by decide) μ hμ)
  rw [productLaw, ProbabilityMeasure.toMeasure_map] at h
  constructor
  · exact integrable_neg_iff.mp (h.comp_measurable (measurable_leafProduct _))
  rw [ThreeSat.Link.clauseCost, productLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_leafProduct _).aemeasurable h.aestronglyMeasurable, ← integral_neg]
  rfl

theorem site_integral {r : ℝ} (hr : 0 ≤ r) (μ : Survey) (hμ : finiteInverse μ) :
    Integrable siteLog (sides r μ) ∧
    ThreeSat.Link.rootCost r.toNNReal μ = -(∫ p, siteLog p ∂sides r μ) := by
  rw [sides_eq hr]
  constructor
  · let rate0 := countRate 3 r.toNNReal
    let ω := productLaw 2 (by decide) μ
    have hu := (sign_inverse rate0 ω (finiteInverse_productLaw 2 (by decide) μ hμ)).1
    have hm : Measurable siteLog := by unfold siteLog z; fun_prop
    apply (hu.comp_fst (signLaw rate0 ω : Measure Factor)).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro p
    have hl : (p.1:ℝ) ≤ z p := by
      unfold z
      linarith only [mul_le_of_le_one_left p.2.2.1.le p.1.2.2]
    have hh : z p ≤ 1 := by
      unfold z
      linarith only [mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr p.2.2.2)]
    have hp := p.1.2.1.trans_le hl
    change ‖Real.log (z p)‖ ≤ (p.1:ℝ)⁻¹
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hp.le hh), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
      ((sub_le_self _ zero_le_one).trans ((inv_le_inv₀ hp p.1.2.1).mpr hl))
  rw [← integral_neg]
  rfl

theorem zero_iff {r : ℝ} (hr : 0 ≤ r) (μ : Survey) (hμ : finiteInverse μ) :
    Zero r μ ↔ score 3 (by decide) r.toNNReal μ = 0 := by
  obtain ⟨hs,he⟩ := site_integral hr μ hμ
  obtain ⟨hc,hf⟩ := clause_integral μ hμ
  rw [ThreeSat.Link.score_eq, Real.coe_toNNReal _ hr, he, hf, sub_eq_zero, mul_neg,
    neg_inj]
  exact ⟨fun h => h.2.2,fun h => ⟨hs,hc,h⟩⟩

end Random3SAT
