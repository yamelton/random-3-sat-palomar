module
public import Stationarity.Clause
import all Stationarity.Clause
@[expose] public section


/-!
# The two clause endpoints

Products preserve the diagonal and the binary posterior support.
They give the same distribution of clause priors in both experiments.
-/

open Filter MeasureTheory Set
namespace Stationarity
noncomputable section

private def priorMul (p : UnitI × UnitI) : UnitI :=
  ⟨(p.1:ℝ)*(p.2:ℝ), mul_nonneg p.1.property.1 p.2.property.1,
     (mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans p.1.property.2⟩

theorem mulLaw_prior (A Q : Law) :
    (mulLaw A Q : Measure Square).map Prod.fst =
    (((A : Measure Square).map Prod.fst).prod
      ((Q : Measure Square).map Prod.fst)).map priorMul := by
  have hm : Measurable priorMul := by unfold priorMul; fun_prop
  rw [mulLaw_measure, Measure.map_map measurable_fst measurable_pairProduct,
    Measure.map_prod_map _ _ measurable_fst measurable_fst,
    Measure.map_map hm (measurable_fst.prodMap measurable_fst)]
  rfl

theorem starClause_prior_eq {A Q B R : Law}
    (hA : (A : Measure Square).map Prod.fst = (B : Measure Square).map Prod.fst)
    (hQ : (Q : Measure Square).map Prod.fst = (R : Measure Square).map Prod.fst) (d : ℕ) :
    (starClause d A Q : Measure Square).map Prod.fst =
    (starClause d B R : Measure Square).map Prod.fst := by
  induction d with
  | zero => exact hA
  | succ d ih =>
    rw [starClause, starClause, mulLaw_prior, mulLaw_prior, ih, hQ]

theorem RevealsNothing.mulLaw {A Q : Law} (ha : RevealsNothing A) (hq : RevealsNothing Q) :
    RevealsNothing (Stationarity.mulLaw A Q) := by
  have hm : MeasurableSet {x : Square | x.2 = x.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  rw [RevealsNothing, mulLaw_measure, ae_map_iff measurable_pairProduct.aemeasurable hm]
  unfold RevealsNothing at ha hq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hq] with z hx hy
  exact Subtype.ext (congrArg₂ (fun x y : UnitI => (x:ℝ)*(y:ℝ)) hx hy)

theorem RevealsBit.mulLaw {A Q : Law} (ha : RevealsBit A) (hq : RevealsBit Q) :
    RevealsBit (Stationarity.mulLaw A Q) := by
  have hm : MeasurableSet {x : Square | x.2 = (0:UnitI) ∨ x.2 = (1:UnitI)} :=
    ((measurableSet_singleton (0:UnitI)).preimage measurable_snd).union
      ((measurableSet_singleton (1:UnitI)).preimage measurable_snd)
  rw [RevealsBit, mulLaw_measure, ae_map_iff measurable_pairProduct.aemeasurable hm]
  unfold RevealsBit at ha hq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hq] with z hx hy
  rcases hx with hx|hx
  · exact Or.inl (Subtype.ext (by simp [pairProduct, hx]))
  rcases hy with hy|hy
  · exact Or.inl (Subtype.ext (by simp [pairProduct, hy]))
  · exact Or.inr (Subtype.ext (by simp [pairProduct, hx, hy]))

theorem RevealsNothing.starClause {A Q : Law} (ha : RevealsNothing A)
    (hq : RevealsNothing Q) (d : ℕ) : RevealsNothing (Stationarity.starClause d A Q) := by
  induction d with
  | zero => exact ha
  | succ d ih => exact ih.mulLaw hq

theorem RevealsBit.starClause {A Q : Law} (ha : RevealsBit A)
    (hq : RevealsBit Q) (d : ℕ) : RevealsBit (Stationarity.starClause d A Q) := by
  induction d with
  | zero => exact ha
  | succ d ih => exact ih.mulLaw hq


/-- Silence incurs zero information cost. -/
theorem clauseCost_silent (ρ : ProbabilityMeasure UnitI) (d : ℕ) :
    clauseCost d (silent ρ) (silent ρ) = 0 := by
  have he := (silent_ae ρ).starClause (silent_ae ρ) d
  unfold RevealsNothing at he
  unfold clauseCost
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [he] with p hp
  rw [hp, bracket_silent]

/-- At perfect revelation the cost is the negative log survival under the
same underlying prior distribution as at the silent endpoint. -/
theorem clauseCost_perfect (ρ : ProbabilityMeasure UnitI) (d : ℕ) :
    clauseCost d (perfect ρ) (perfect ρ) =
      ∫ p : Square, -Real.log (1-(p.1:ℝ)) ∂(starClause d (silent ρ) (silent ρ) : Measure Square) := by
  have he := (perfect_ae ρ).starClause (perfect_ae ρ) d
  unfold RevealsBit at he
  have h := (perfect_admissible ρ).1.trans (silent_admissible ρ).1.symm
  let f := fun x : UnitI => -Real.log (1-(x:ℝ))
  have hm : Measurable f := by unfold f; fun_prop
  have ht := congrArg (fun m => ∫ x, f x ∂m) (starClause_prior_eq h h d)
  simp only [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable] at ht
  refine Eq.trans ?_ ht
  unfold clauseCost
  refine integral_congr_ae ?_
  filter_upwards [he] with p hp
  exact bracket_perfect _ _ (by rcases hp with hz|hz <;> simp [hz])

end
end Stationarity

