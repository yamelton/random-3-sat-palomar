module
public import Stationarity.LogRow
import all Stationarity.LogRow
public import Stationarity.LogTail
import all Stationarity.LogTail
public import Stationarity.Clause
import all Stationarity.Clause
@[expose] public section


/-! The opposite sign sees an independent background and a pair of reports
sharing the clause. Derive the moment factorizations and integrability used
in the signed logarithmic series from the actual product law. -/
open MeasureTheory Set
namespace Stationarity
noncomputable section

def backgroundClause (Q : Law) : Measure (Square × Square) :=
  (Q : Measure Square).prod (mulLaw Q Q : Measure Square)

instance backgroundClause_prob (Q : Law) : IsProbabilityMeasure (backgroundClause Q) := by
  unfold backgroundClause
  infer_instance

def oppositeLog (Q : Law) (r : ℝ) : ℝ :=
  (3*r/2) * (∫ z, ((1 - (z.1.1:ℝ) * z.2.2)/(1 - (z.1.1:ℝ) * z.2.1)) *
    logCost z.2.2 - logCost z.2.1 ∂backgroundClause Q)

variable {Q : Law}

theorem product_report_log (hy : ∀ᵐ p ∂(Q : Measure Square), (p.2:ℝ) < 1)
    (hl : Integrable (fun p : Square => logCost p.2) (Q : Measure Square)) :
    (∀ᵐ p ∂(mulLaw Q Q : Measure Square), (p.2:ℝ) < 1) ∧
    Integrable (fun p : Square => logCost p.2) (mulLaw Q Q : Measure Square) := by
  let m := (Q : Measure Square).prod (Q : Measure Square)
  have he : ∀ᵐ z ∂m, (z.1.2:ℝ) < 1 := Measure.quasiMeasurePreserving_fst.ae hy
  have hb (z : Square × Square) : ((pairProduct z).2:ℝ) ≤ (z.1.2:ℝ) :=
    mul_le_of_le_one_right z.1.2.property.1 z.2.2.property.2
  have hm : Measurable (fun p : Square => logCost p.2) := by unfold logCost; fun_prop
  rw [mulLaw_measure, ae_map_iff (p := fun p : Square => (p.2:ℝ) < 1)
      measurable_pairProduct.aemeasurable (measurableSet_lt
        (measurable_subtype_coe.comp measurable_snd) measurable_const),
      integrable_map_measure hm.aestronglyMeasurable measurable_pairProduct.aemeasurable]
  refine ⟨he.mono (fun z hz => (hb z).trans_lt hz), ?_⟩
  have hh : Integrable (fun z : Square × Square => logCost z.1.2) m := by
    simpa only [mul_one] using hl.mul_prod (integrable_const (μ := (Q : Measure Square)) (1:ℝ))
  refine hh.mono' (hm.comp measurable_pairProduct).aestronglyMeasurable ?_
  filter_upwards [he] with z hz
  change ‖logCost (pairProduct z).2‖ ≤ logCost z.1.2
  rw [Real.norm_of_nonneg (logCost_nonneg _)]
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hz) (sub_le_sub_left (hb z) 1))

theorem background_moment (Q : Law) (j n l : ℕ) :
    (∫ z, (z.1.1:ℝ)^j * (z.2.1:ℝ)^l * (z.2.2:ℝ)^n ∂backgroundClause Q) =
       priorPower Q j * (mixedMoment Q n l)^2 := by
  rw [← priorPower_integral,sq,← mulLaw_moment]
  unfold mixedMoment backgroundClause
  rw [← integral_prod_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

def actualLogRow (ρ : ProbabilityMeasure UnitI) (r : ℝ) (hp : PriorSurvival Q)
    (hy : ∀ᵐ p ∂(Q : Measure Square), (p.2:ℝ) < 1)
    (hl : Integrable (fun p : Square => logCost p.2) (Q : Measure Square)) :
    LogRowData ρ Q r (oppositeLog Q r) where
  Ω := Square × Square
  μ := backgroundClause Q
  x z := z.1.1
  p z := z.2.1
  y z := z.2.2
  mx := by fun_prop
  mp := by fun_prop
  my := by fun_prop
  range := by
    unfold backgroundClause
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.1,
      Measure.quasiMeasurePreserving_snd.ae (hp.mulLaw Q).1,
      Measure.quasiMeasurePreserving_snd.ae (product_report_log hy hl).1] with z hx hu hv
    exact ⟨⟨z.1.1.property.1,hx⟩,⟨z.2.1.property.1,hu⟩,⟨z.2.2.property.1,hv⟩⟩
  factor := background_moment Q
  prior j l := by simpa [priorPower] using background_moment Q j 0 l
  integrable := by
    have hc := hp.mulLaw Q
    have h := hp.2.mul_prod ((product_report_log hy hl).2.add (prior_log_integrable hc.1 hc.2))
    unfold backgroundClause
    refine h.mono' (by apply Measurable.aestronglyMeasurable; unfold logCost; fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.1] with z hz
    dsimp only [Pi.add_apply]
    have hu := add_nonneg (logCost_nonneg z.2.2) (logCost_nonneg z.2.1)
    have hle := mul_le_of_le_one_right z.1.1.property.1 z.2.1.property.2
    have h := inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_left hle 1)
    rw [Real.norm_of_nonneg (mul_nonneg hu (inv_nonneg.mpr (sub_nonneg.mpr
      (hle.trans hz.le)))),mul_comm]
    exact mul_le_mul_of_nonneg_right h hu
  insert := rfl

end
end Stationarity

