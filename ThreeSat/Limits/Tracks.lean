module
public import ThreeSat.Limits.Envelope
import all ThreeSat.Limits.Envelope
@[expose] public section


/-! A small closure calculus for observables. A denominator can be
removed regardless of how close it gets to zero. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Limits

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
   {P : ℕ → Law Ω} {μ : Measure Ω}


structure Tracks (P : ℕ → Law Ω) (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  integrable : Integrable f μ
  tendsto : Tendsto (fun n => (P n).E f) atTop (𝓝 (∫ x, f x ∂μ))

namespace Tracks
variable {f g : Ω → ℝ} {a : ℝ}

theorem of_mean (h : Mean μ f a) (ht : Tendsto (fun n => (P n).E f) atTop (𝓝 a)) :
    Tracks P μ f := ⟨h.integrable,h.eq.symm ▸ ht⟩

theorem limit (h : Tracks P μ f) (hf : Mean μ f a) :
    Tendsto (fun n => (P n).E f) atTop (𝓝 a) := hf.eq ▸ h.tendsto

theorem congr (h : Tracks P μ f) (he : ∀ p, f p = g p) : Tracks P μ g :=
  funext he ▸ h

theorem mean (h : Tracks P μ f) : Mean μ f (∫ x, f x ∂μ) := Mean.of_int h.integrable

theorem const [IsProbabilityMeasure μ] (a : ℝ) : Tracks P μ (fun _ => a) :=
  of_mean (Mean.const μ a) (by simp)

theorem sub (hf : Tracks P μ f) (hg : Tracks P μ g) :
    Tracks P μ (fun x => f x - g x) :=
  of_mean (hf.mean.sub hg.mean) (by simp only [Law.E_sub]; exact hf.tendsto.sub hg.tendsto)
theorem add (hf : Tracks P μ f) (hg : Tracks P μ g) :
    Tracks P μ (fun x => f x + g x) :=
  of_mean (hf.mean.add hg.mean) (by simp only [Law.E_add]; exact hf.tendsto.add hg.tendsto)
theorem scale (hf : Tracks P μ f) (a : ℝ) : Tracks P μ (fun x => a*f x) :=
  of_mean (hf.mean.scale a) (by simp only [Law.E_scale]; exact hf.tendsto.const_mul _)

theorem sum {ι : Type} (s : Finset ι) {f : ι → Ω → ℝ}
    (h : ∀ i ∈ s, Tracks P μ (f i)) :
    Tracks P μ (fun x => ∑ i ∈ s, f i x) := by
  refine of_mean (Mean.finite_sum s (fun i hi => (h i hi).mean)) ?_
  simp only [Law.E_sum]
  exact tendsto_finset_sum s fun i hi => (h i hi).tendsto

theorem row {f : ℕ → Ω → ℝ} (h : ∀ i, Tracks P μ (f i)) (k : ℕ) :
    Tracks P μ (fun x => Upper.row k (fun i => f i x)) :=
  sum _ (fun i _ => (h i).scale _)

theorem lift {φ : Γ → Ω} {Q : ℕ → Law Γ} {ν : Measure Γ} (hφ : Measurable φ)
    (hf : Measurable f) (h : Tracks Q ν (fun p => f (φ p))) :
    Tracks (fun n => (Q n).map φ) (ν.map φ) f := by
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mpr h.integrable,?_⟩
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable]
  exact h.tendsto

theorem mass {q : Ω → ℝ} (hq : ∀ p, q p ∈ Set.Ico (0:ℝ) 1)
    (hf : ∀ p, 0 ≤ f p) (hi : Integrable f μ)
    (h : ∀ j : ℕ, Tracks P μ (fun p => q p^j * ((1-q p)*f p))) :
    HasSum (fun j : ℕ => ∫ p, q p^j * ((1-q p)*f p) ∂μ) (∫ p, f p ∂μ) :=
  Info.positive_sum (fun j => (h j).mean) (fun j p => mul_nonneg (pow_nonneg (hq p).1 j)
    (mul_nonneg (sub_nonneg.mpr (hq p).2.le) (hf p))) hi fun p => geometric (hq p) (f p)

theorem divide [IsProbabilityMeasure μ] {q : Ω → ℝ}
    (hq : ∀ p, q p ∈ Set.Ico (0:ℝ) 1)
    (hp : ∀ j : ℕ, Tracks P μ (fun p => q p ^ j))
    (hf : Measurable f) (hr : ∀ p, Valid (f p))
    (h : ∀ j : ℕ, Tracks P μ (fun p => q p^j * ((1-q p)*f p))) :
    Tracks P μ f := by
  have hi := Tree.bounded' (μ := μ) hf hr
  have ho (j : ℕ) : Tracks P μ (fun p => q p^j * ((1-q p)*1)) :=
    ((hp j).sub (hp (j+1))).congr (by intro p; rw [pow_succ]; ring)
  refine ⟨hi,envelope_limit (a := fun n j => (P n).E (fun p => q p^j * ((1-q p)*f p)))
    (b := fun n j => (P n).E (fun p => q p^j * ((1-q p)*1)))
    (v := fun n => (P n).E (fun _ => 1))
    (fun n j => Law.E_nonneg _ fun p => mul_nonneg (pow_nonneg (hq p).1 _)
      (mul_nonneg (sub_nonneg.mpr (hq p).2.le) (hr p).1))
    (fun n j => Law.E_mono _ fun p => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hr p).2 (sub_nonneg.mpr (hq p).2.le)) (pow_nonneg (hq p).1 _))
    (fun n => finite_series (P n) (fun p => geometric (hq p) (f p)))
    (fun n => finite_series (P n) (fun p => geometric (hq p) 1))
    (fun j => (h j).tendsto) (fun j => (ho j).tendsto)
    (mass hq (fun p => (hr p).1) hi h)
    (mass hq (fun _ => zero_le_one) (integrable_const _) ho) (const 1).tendsto⟩

end Tracks
end ThreeSat.Limits


