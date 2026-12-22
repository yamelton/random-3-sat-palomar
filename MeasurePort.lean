module
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public section

namespace MeasureTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}

/-- Retain the explicit measurability proof when passing to an image measure. -/
theorem Measure.isProbabilityMeasure_map [IsProbabilityMeasure μ] {f : α → β}
    (_hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) := inferInstance

/-- Turn the pointwise bound used by the paper into an almost-everywhere bound. -/
theorem Integrable.mulByBounded {F : Type*} [NormedDivisionRing F] {f g : α → F}
    (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
    (bound : ∃ C, ∀ x, ‖f x‖ ≤ C) : Integrable (fun x => f x * g x) μ := by
  obtain ⟨C, h⟩ := bound
  exact hg.bdd_mul hf (ae_of_all _ h)

end MeasureTheory
