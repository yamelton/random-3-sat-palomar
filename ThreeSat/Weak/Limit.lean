module
public import MeasurePort
public import ThreeSat.Weak.Cube
import all ThreeSat.Weak.Cube
@[expose] public section


/-! Weak convergence for laws on a half-open interval and its square. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

variable {Ω Γ : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [MetrizableSpace Ω]
  [SecondCountableTopology Ω] [BorelSpace Ω]
  [MeasurableSpace Γ] [TopologicalSpace Γ] [MetrizableSpace Γ]
  [SecondCountableTopology Γ] [BorelSpace Γ]
  {P : ℕ → Law Ω} {Q : ℕ → Law Γ}
  {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


def Limit (P : ℕ → Law Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :=
  Tendsto (fun n => (P n).probability) atTop (𝓝 (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω))

omit [SecondCountableTopology Ω] [SecondCountableTopology Γ] in
theorem measure_map (P : Law Ω) {f : Ω → Γ} (hf : Measurable f) :
    (P.map f).measure = P.measure.map f := by
  haveI : IsProbabilityMeasure (P.measure.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    Law.integral_E,Law.integral_E]
  rfl

theorem measure_prod (P : Law Ω) (Q : Law Γ) : (P.prod Q).measure = P.measure.prod Q.measure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_prod _ (g.integrable _),Law.integral_E,Law.integral_E,Law.E_prod]
  simp only [Law.integral_E]

omit [SecondCountableTopology Ω] in
theorem of_continuous (h : ∀ f : Ω → ℝ, Continuous f →
    Tendsto (fun n => (P n).E f) atTop (𝓝 (∫ x, f x ∂μ))) : Limit P μ := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact (h f f.continuous).congr' (Eventually.of_forall fun n => ((P n).integral_E f).symm)

omit [SecondCountableTopology Ω] [SecondCountableTopology Γ] in
theorem of_inducing {f : Ω → Γ} (hf : Topology.IsInducing f)
    [IsProbabilityMeasure (μ.map f)] (h : Limit (fun n => (P n).map f) (μ.map f)) :
    Limit P μ := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  apply BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
  intro g hg
  apply integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure (f := g) hg
  intro U hu
  obtain ⟨V,hv,rfl⟩ := hf.isOpen_iff.mp hu
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hv
  change μ.map f V ≤ liminf (fun n => ((P n).map f).measure V) atTop at he
  simp only [measure_map _ hf.continuous.measurable,
    Measure.map_apply hf.continuous.measurable hv.measurableSet] at he
  exact he

namespace Limit
variable (h : Limit P μ)
include h

theorem prod (k : Limit Q ν) : Limit (fun n => (P n).prod (Q n)) (μ.prod ν) := by
  have he := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (Tendsto.prodMk_nhds h k)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  exact Subtype.ext (measure_prod _ _).symm

omit [SecondCountableTopology Ω] [SecondCountableTopology Γ] in
theorem map {f : Ω → Γ} (hf : Continuous f) [IsProbabilityMeasure (μ.map f)] :
    Limit (fun n => (P n).map f) (μ.map f) := by
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf
  refine he.congr' (Eventually.of_forall fun n => ?_)
  exact Subtype.ext (measure_map _ hf.measurable).symm

omit [SecondCountableTopology Ω] in
theorem integral {f : Ω → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => (P n).E f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let g : Ω →ᵇ ℝ := ⟨⟨f,hf⟩,2*B,fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hb x,hb y])⟩
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
  exact he.congr' (Eventually.of_forall fun n => (P n).integral_E f)

omit [SecondCountableTopology Ω] in
theorem sub {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) : Limit (P ∘ m) μ :=
  Tendsto.comp h hm

end Limit
end ThreeSat.Weak
