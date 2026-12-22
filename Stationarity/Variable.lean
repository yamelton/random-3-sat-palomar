module
public import Stationarity.Weighted
import all Stationarity.Weighted
@[expose] public section


open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Stationarity.Signs
variable {Q R : Law}

theorem prior_preserved (hc : Calibrated (Q : Measure Square)) (hs : priorSafe Q) :
    (physical Q).map Prod.fst = structural Q := by
  apply Measure.ext_of_lintegral
  intro f hf
  let k := fun z => u (pri z)
  have hk : Measurable k := u_m.comp pri_m
  unfold physical structural
  rw [Measure.map_map measurable_fst out_m]
  change (∫⁻ p, f p ∂(((both Q).withDensity t).map k)) = ∫⁻ p, f p ∂((both Q).map k)
  rw [lintegral_map hf hk, lintegral_map hf hk,
      lintegral_withDensity_eq_lintegral_mul _ t_m (g := fun z => f (k z)) (hf.comp hk)]
  exact tilted hc hs (g := fun p => f (u p)) (hf.comp u_m)

theorem normalized (hc : Calibrated (Q : Measure Square)) (hs : priorSafe Q) :
    IsProbabilityMeasure (physical Q) := by
  constructor
  have he := congrArg (fun μ : Measure UnitI => μ univ) (prior_preserved hc hs)
  dsimp only [structural] at he
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ,
    Measure.map_apply (show Measurable (fun z => u (pri z)) from u_m.comp pri_m) MeasurableSet.univ, preimage_univ, preimage_univ,
    measure_univ (μ := both Q)] at he

theorem structural_eq (h : (Q : Measure Square).map Prod.fst =
    (R : Measure Square).map Prod.fst) : structural Q = structural R := by
  have he (A : Law) : structural A =
      (((A : Measure Square).map Prod.fst).prod
        ((A : Measure Square).map Prod.fst)).map u := by
    rw [Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map u_m (measurable_fst.prodMap measurable_fst)]
    rfl
  rw [he Q,he R,h]

theorem output_calibrated (hc : Calibrated (Q : Measure Square)) (hs : priorSafe Q) :
    Calibrated (physical Q) := by
  have ha (g : UnitI → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ p, hit p.2 * g p.1 ∂physical Q) =
        ∫⁻ p, hit p.1 * g p.1 ∂physical Q := by
    have hl : Measurable (fun p : Square => hit p.2 * g p.1) := by fun_prop
    have hr : Measurable (fun p : Square => hit p.1 * g p.1) := by fun_prop
    unfold physical
    rw [lintegral_map hl out_m, lintegral_map hr out_m,
      lintegral_withDensity_eq_lintegral_mul _ t_m (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ t_m (by fun_prop)]
    exact (tilted_u hc (g := fun p => g (u p)) (by fun_prop)).trans
      (tilted hc hs (g := fun p => hit (u p) * g (u p)) (by fun_prop)).symm
  intro l
  let f (x : UnitI) := ENNReal.ofReal ((x:ℝ)^l)
  have hf : Measurable f := by unfold f; fun_prop
  have hm (n k : ℕ) :
      mixedMoment (physical Q) n k =
      (∫⁻ p, ENNReal.ofReal ((p.2:ℝ)^n * (p.1:ℝ)^k) ∂physical Q).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p =>
      mul_nonneg (pow_nonneg p.2.property.1 _) (pow_nonneg p.1.property.1 _))
      (by apply Measurable.aestronglyMeasurable; fun_prop)
  rw [hm,hm]
  simp only [pow_one,pow_zero,one_mul,pow_succ' _ l, show ∀ x y : UnitI, ENNReal.ofReal ((x:ℝ)*(y:ℝ)^l) = hit x * f y from
    fun x y => ENNReal.ofReal_mul x.property.1]
  exact congrArg ENNReal.toReal (ha f hf)

end Stationarity.Signs
