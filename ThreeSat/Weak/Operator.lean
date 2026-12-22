module
public import ThreeSat.Weak.Change
import all ThreeSat.Weak.Change
@[expose] public section


/-! Integrating continuously varying functions with a varying
parameter and an independent changing measure. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak


namespace Vary

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F G : ℕ → X → ℝ} {f g : X → ℝ} {B C : ℝ}

theorem fixed (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) :
    Vary (fun _ => f) f B :=
  ⟨fun _ => hb,hf,fun {_ _ x} _ hu => (hf.tendsto x).comp hu⟩

theorem comp (h : Vary F f B) {p : Y → X} (hp : Continuous p) :
    Vary (fun n y => F n (p y)) (fun y => f (p y)) B :=
  ⟨fun _ _ => h.bound _ _,h.cont.comp hp,fun {_ _ x} hm hu =>
    h.pass hm ((hp.tendsto x).comp hu)⟩

theorem add (h : Vary F f B) (k : Vary G g C) :
    Vary (fun n x => F n x + G n x) (fun x => f x + g x) (B+C) :=
  ⟨fun _ _ => (abs_add_le _ _).trans (add_le_add (h.bound _ _) (k.bound _ _)),
    h.cont.add k.cont,fun hm hu => (h.pass hm hu).add (k.pass hm hu)⟩

theorem scale (h : Vary F f B) {c : ℕ → ℝ} {x : ℝ} (hc : Tendsto c atTop (𝓝 x))
    (hl : ∀ n, |c n| ≤ C) :
    Vary (fun n y => c n * F n y) (fun y => x * f y) (C*B) :=
  ⟨fun n y => by
      rw [abs_mul]
      exact mul_le_mul (hl _) (h.bound _ _) (abs_nonneg _) ((abs_nonneg _).trans (hl n)),
    continuous_const.mul h.cont,fun hm hu => (hc.comp hm).mul (h.pass hm hu)⟩

theorem int [MeasurableSpace X] [MetrizableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (h : Vary F f B) :
    Integrable f μ :=
  Integrable.of_bound h.cont.measurable.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h.norm x))

variable [FirstCountableTopology Y] [MeasurableSpace X] [MetrizableSpace X] [BorelSpace X]
    {P : ℕ → Law X} {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ℕ → X × Y → ℝ} {u : X × Y → ℝ}

theorem integrate (h : Vary U u B) (hp : Limit P μ) :
    Vary (fun n y => (P n).E (fun x => U n (x,y)))
      (fun y => ∫ x, u (x,y) ∂μ) B := by
  refine ⟨fun n y => (Law.E_abs _ _).trans (Law.E_le _ fun _ _ => h.bound _ _),?_,?_⟩
  · exact continuous_of_dominated (F := fun y x => u (x,y))
      (fun y => (h.cont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable)
      (fun y => ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h.norm _))
      (integrable_const B) (ae_of_all _ fun x => h.cont.comp (continuous_const.prodMk continuous_id))
  intro m v y hm hv
  refine (hp.sub hm).vary (B := B) ⟨fun _ _ => h.bound _ _,
    h.cont.comp (continuous_id.prodMk continuous_const),?_⟩
  intro l w x hl hw
  exact h.pass (hm.comp hl) (hw.prodMk_nhds (hv.comp hl))

end Vary
end ThreeSat.Weak

