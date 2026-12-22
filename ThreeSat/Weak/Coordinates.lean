module
public import MeasurePort
public import ThreeSat.Weak.Change
import all ThreeSat.Weak.Change
public import ThreeSat.Stability.Distribution
import all ThreeSat.Stability.Distribution
@[expose] public section


/-! Criteria in the exact spaces of messages and of cavity fields. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

open Stability

def closedMsg (x : Msg) : UnitInterval := ⟨x.val,x.2.1,x.2.2.le⟩
def closedFactor (x : Factor) : UnitInterval := ⟨x.val,x.2.1.le,x.2.2⟩

theorem msg_inducing : Topology.IsInducing closedMsg :=
  Topology.IsInducing.subtypeVal.of_comp_iff.mp
    (Topology.IsInducing.subtypeVal (t := Set.Ico (0:ℝ) 1))

theorem factor_inducing : Topology.IsInducing closedFactor :=
  Topology.IsInducing.subtypeVal.of_comp_iff.mp
    (Topology.IsInducing.subtypeVal (t := Set.Ioc (0:ℝ) 1))

theorem messages {P : ℕ → Law Msg} {μ : Measure Msg} [IsProbabilityMeasure μ]
    (h : ∀ i : ℕ, Tendsto (fun n => (P n).E (fun p => p.val^i)) atTop (𝓝 (moment μ i))) :
    Limit P μ := by
  haveI : IsProbabilityMeasure (μ.map closedMsg) :=
    Measure.isProbabilityMeasure_map msg_inducing.continuous.measurable.aemeasurable
  apply of_inducing msg_inducing
  refine of_continuous fun _ hf => powers.converge ?_ hf
  intro i
  rw [integral_map msg_inducing.continuous.measurable.aemeasurable
    (powers.cont _).measurable.aestronglyMeasurable]
  exact h i

theorem fields {P : ℕ → Law Pair} {μ : Measure Pair} [IsProbabilityMeasure μ]
    (h : ∀ i j : ℕ, Tendsto (fun n => (P n).E (fun p => p.1.val^i * p.2.val^j))
      atTop (𝓝 (∫ p, p.1.val^i * p.2.val^j ∂μ))) :
    Limit P μ := by
  have he := factor_inducing.prodMap factor_inducing
  haveI : IsProbabilityMeasure (μ.map (Prod.map closedFactor closedFactor)) :=
    Measure.isProbabilityMeasure_map he.continuous.measurable.aemeasurable
  apply of_inducing he
  refine of_continuous fun _ hf => mixed.converge ?_ hf
  intro i
  rw [integral_map he.continuous.measurable.aemeasurable
    (mixed.cont _).measurable.aestronglyMeasurable]
  exact h i.1 i.2

end ThreeSat.Weak


