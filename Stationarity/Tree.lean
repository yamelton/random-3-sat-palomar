module
public import Stationarity.Poisson
import all Stationarity.Poisson
public import Stationarity.Variable
import all Stationarity.Variable
@[expose] public section


/-! The selected prior solves the unweighted recursion. The same prior
is preserved by the physical update of every calibrated report. -/
open MeasureTheory Set Filter
noncomputable section
namespace Stationarity
open Signs
namespace Signs
variable {Q : Law}

private def positiveRow (Q : Law) := ∀ᵐ p ∂(Q : Measure Square), 0 < (p.1:ℝ)

private theorem positive_product {R : Law} (ha : positiveRow Q) (hb : positiveRow R) :
    positiveRow (mulLaw Q R) := by
  rw [positiveRow, mulLaw_measure, ae_map_iff (p := fun p : Square => 0 < (p.1:ℝ))
    measurable_pairProduct.aemeasurable (measurableSet_lt measurable_const
      (measurable_subtype_coe.comp measurable_fst))]
  unfold positiveRow at ha hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hb] with z hx hy
  exact mul_pos hx hy

private theorem positive_star (ha : positiveRow Q) (n : ℕ) :
    positiveRow (starClause n Q Q) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact positive_product ih ha

theorem fixed_safe (h : PriorSurvival Q) (d n : ℕ) :
    priorSafe (fixedRow d Q n) := by
  cases n with
  | zero =>
    simp [priorSafe,fixedRow]
  | succ n =>
    have hp : positiveRow (flipLaw (starClause (d-1) Q Q)) := by
      rw [positiveRow, flipLaw, ProbabilityMeasure.toMeasure_map,
        ae_map_iff (p := fun p : Square => 0 < (p.1:ℝ)) flipPair_meas.aemeasurable
          (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))]
      exact (h.starClause Q (d-1)).1.mono fun _ he => sub_pos.mpr he
    rw [fixedRow, priorSafe, flipLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (p := fun p : Square => (p.1:ℝ) < 1) flipPair_meas.aemeasurable
        (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const)]
    exact (positive_star hp n).mono fun _ he => sub_lt_self _ he

theorem poisson_safe (h : PriorSurvival Q) (d : ℕ) (r : ℝ) :
    priorSafe (poissonRow d r Q) :=
  iidRow_ae (signCounts d r) d Q (P := fun p => (p.1:ℝ) < 1)
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const)
    (fixed_safe h d)

end Signs

/-- Only the behavior on admissible inputs is used. -/
def treeUpdate (d : ℕ) (r : ℝ) (Q : Law) : Law := by
  classical
  exact if h : IsProbabilityMeasure (physical (poissonRow d r Q)) then
    ⟨physical (poissonRow d r Q), h⟩ else Q

variable {ρ : ProbabilityMeasure UnitI} {Q : Law} {d : ℕ} {r : ℝ}

theorem tree_law (hc : Calibrated (Q : Measure Square)) (hp : PriorSurvival Q)
    (d : ℕ) (r : ℝ) :
    (treeUpdate d r Q : Measure Square) = physical (poissonRow d r Q) := by
  have hn : IsProbabilityMeasure (physical (poissonRow d r Q)) := normalized (iidRow_calibrated hc (signCounts d r) d) (poisson_safe hp d r)
  unfold treeUpdate
  erw [dif_pos hn]
  rfl

structure PriorFixed (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ) : Prop where
  below : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1
  integrable : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI)
  recursion : structural (poissonRow d r (silent ρ)) = (ρ : Measure UnitI)

namespace PriorFixed
variable (F : PriorFixed ρ d r)
include F

theorem preserves (hQ : Q ∈ admissible ρ) : treeUpdate d r Q ∈ admissible ρ := by
  have hp := priorSurvival_of_admissible hQ F.below F.integrable
  have hc : Calibrated (poissonRow d r Q : Measure Square) := iidRow_calibrated hQ.2 (signCounts d r) d
  have he := (iidRow_rule (signCounts d r) d).prior (hQ.1.trans (silent_admissible ρ).1.symm)
  change (treeUpdate d r Q : Measure Square).map Prod.fst = (ρ : Measure UnitI) ∧
    Calibrated (treeUpdate d r Q : Measure Square)
  rw [tree_law hQ.2 hp, prior_preserved hc (poisson_safe hp d r)]
  exact ⟨(structural_eq he).trans F.recursion, output_calibrated hc (poisson_safe hp d r)⟩

theorem silent_fixed : treeUpdate d r (silent ρ) = silent ρ := by
  have hQ := silent_admissible ρ
  have hp := priorSurvival_of_admissible hQ F.below F.integrable
  apply (silent_iff (F.preserves hQ)).2
  have he := (iidRow_rule (signCounts d r) d).silent (silent_ae ρ)
  have hm : MeasurableSet {p : Square | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  rw [RevealsNothing,tree_law hQ.2 hp,physical,ae_map_iff out_m.aemeasurable hm]
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  rw [← ae_iff]
  unfold RevealsNothing at he
  unfold both
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z ha hb
  exact congrArg u (Prod.ext ha hb)

theorem perfect_fixed : treeUpdate d r (perfect ρ) = perfect ρ := by
  have hQ := perfect_admissible ρ
  have hp := priorSurvival_of_admissible hQ F.below F.integrable
  apply (perfect_iff (F.preserves hQ)).2
  have he := (iidRow_rule (signCounts d r) d).perfect (perfect_ae ρ)
  have hm : MeasurableSet {p : Square | p.2 = (0:UnitI) ∨ p.2 = 1} :=
    ((measurableSet_singleton _).preimage measurable_snd).union
      ((measurableSet_singleton _).preimage measurable_snd)
  rw [RevealsBit,tree_law hQ.2 hp,physical,ae_map_iff out_m.aemeasurable hm]
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  rw [← ae_iff]
  unfold RevealsBit at he
  unfold both
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z ha hb
  change u (z.1.2,z.2.2) = 0 ∨ u (z.1.2,z.2.2) = 1
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb,u,N,Z,Subtype.ext_iff]

end PriorFixed
end Stationarity
