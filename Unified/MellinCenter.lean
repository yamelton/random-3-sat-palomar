module
public import MeasurePort
public import Unified.MellinKernel
import all Unified.MellinKernel
@[expose] public section


/-! Exact projection away from affine functions of each inserted posterior
separately. No regular conditional law is needed. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ} {f g : Pair → ℝ}

def signed (d : ℕ) (Q R : Law) (u : Square → ℝ) :=
  (∫ p, u p ∂(warning d R : Measure Square)) - (∫ p, u p ∂(warning d Q : Measure Square))

def center (u : Square → ℝ) (p : Square) :=
  u p - (u (p.1,0) + (p.2:ℝ) * (u (p.1,1) - u (p.1,0)))

theorem center_integral (hp : PriorSurvival Q) (hc : Calibrated (Q : Measure Square))
    {u : Square → ℝ} (m : Measurable u) {K : ℝ} (k : ∀ p, |u p| ≤ K * W p) :
    (∫ p, center u p ∂(Q : Measure Square)) = (∫ p, u p ∂(Q : Measure Square)) -
      ∫ x, u (x,0) + (x:ℝ) * (u (x,1) - u (x,0)) ∂(Q : Measure Square).map Prod.fst := by
  let a (x : UnitI) := u (x,0)
  let b (x : UnitI) := u (x,1) - u (x,0)
  let w (x : UnitI) := a x + (x:ℝ) * b x
  have ha : Measurable a := m.comp (measurable_id.prodMk measurable_const)
  have hb : Measurable b := (m.comp (measurable_id.prodMk measurable_const)).sub ha
  have hw : Measurable w := ha.add (measurable_subtype_coe.mul hb)
  have hi : Integrable W (Q : Measure Square) := (integrable_const 1).add hp.2
  have hu : Integrable u (Q : Measure Square) :=
    (hi.const_mul K).mono' m.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact k p)
  have h (y : UnitI) : Integrable (fun p : Square => u (p.1,y)) (Q : Measure Square) :=
    (hi.const_mul K).mono'
      (m.comp (measurable_fst.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact k (p.1,y))
  have bi : Integrable (fun p : Square => b p.1) (Q : Measure Square) := (h 1).sub (h 0)
  have wi : Integrable (fun p : Square => w p.1) (Q : Measure Square) :=
    (h 0).add (bi.mulByBounded (measurable_subtype_coe.comp measurable_fst).aestronglyMeasurable
      ⟨1,fun p => by rw [Real.norm_eq_abs,abs_of_nonneg p.1.property.1]; exact p.1.property.2⟩)
  have hm : Measurable[priorInfo] (Prod.fst : Square → UnitI) := comap_measurable _
  obtain ⟨ai,ae⟩ := affine_cancels hc (hb.comp hm).stronglyMeasurable bi
  have e : center u = fun p => u p - (w p.1 + ((p.2:ℝ)-p.1) * b p.1) := by
    funext p
    unfold center w a b
    ring
  change _ = _ - ∫ x, w x ∂(Q : Measure Square).map Prod.fst
  have ci : Integrable (fun p : Square => w p.1 + ((p.2:ℝ)-p.1) * b p.1) (Q : Measure Square) := wi.add ai
  simp only [Function.comp_apply] at ai ae
  rw [e,integral_map measurable_fst.aemeasurable hw.aestronglyMeasurable,
    integral_sub hu ci,integral_add wi ai,ae,add_zero]

theorem signed_center (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ)
    {u : Square → ℝ} (m : Measurable u) {K : ℝ} (k : ∀ p, |u p| ≤ K * W p) :
    signed d Q R u = signed d Q R (center u) := by
  have q : PriorSurvival (warning d Q) := hp.starClause Q (d-1)
  have t : PriorSurvival (warning d R) := hr.starClause R (d-1)
  have b := hQ.1.trans hR.1.symm
  have e : (warning d Q : Measure Square).map Prod.fst =
      (warning d R : Measure Square).map Prod.fst := starClause_prior_eq b b _
  rw [signed,signed,center_integral t (starClause_calibrated hR.2 hR.2 _) m k,
    center_integral q (starClause_calibrated hQ.2 hQ.2 _) m k,e]
  ring

end Stationarity.PoissonMix
