module
public import Mathlib
@[expose] public section


/-! Compact bookkeeping for finite expectations. Integrability is part of every
statement so the zero convention for a divergent integral cannot supply a bound. -/

open MeasureTheory
noncomputable section

namespace ThreeSat

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {f g : Ω → ℝ} {a b : ℝ}

structure Mean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  eq : (∫ x, f x ∂μ) = a

namespace Mean

theorem of_int (h : Integrable f μ) : Mean μ f (∫ x, f x ∂μ) := ⟨h,rfl⟩

theorem const (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    Mean μ (fun _ => a) a := ⟨integrable_const _, by simp⟩

theorem add (h : Mean μ f a) (k : Mean μ g b) : Mean μ (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable,by rw [integral_add h.integrable k.integrable,h.eq,k.eq]⟩

theorem sub (h : Mean μ f a) (k : Mean μ g b) : Mean μ (fun x => f x - g x) (a-b) :=
  ⟨h.integrable.sub k.integrable,by rw [integral_sub h.integrable k.integrable,h.eq,k.eq]⟩

theorem scale (h : Mean μ f a) (c : ℝ) : Mean μ (fun x => c*f x) (c*a) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.eq]⟩

theorem mul (h : Mean μ f a) (c : ℝ) : Mean μ (fun x => f x*c) (a*c) :=
  ⟨h.integrable.mul_const c, by rw [integral_mul_const, h.eq]⟩

theorem div (h : Mean μ f a) (c : ℝ) : Mean μ (fun x => f x/c) (a/c) := by
  simpa only [div_eq_mul_inv] using h.mul c⁻¹

theorem mono (h : Mean μ f a) (k : Mean μ g b) (hfg : ∀ x, f x ≤ g x) : a ≤ b := by
  rw [← h.eq,← k.eq]
  exact integral_mono h.integrable k.integrable hfg

theorem congr (h : Mean μ f a) (hfg : ∀ x, f x = g x) (hab : a = b := by rfl) :
    Mean μ g b := hab ▸ (funext hfg) ▸ h

theorem prod [SFinite μ] [SFinite ν] {h : Γ → ℝ} (hf : Mean μ f a) (hh : Mean ν h b) :
    Mean (μ.prod ν) (fun x => f x.1*h x.2) (a*b) :=
  ⟨hf.integrable.mul_prod hh.integrable, by rw [integral_prod_mul,hf.eq,hh.eq]⟩

theorem fst [SFinite μ] (hf : Mean μ f a) (ν : Measure Γ) [IsProbabilityMeasure ν] :
    Mean (μ.prod ν) (fun x => f x.1) a := by
  simpa only [mul_one] using hf.prod (Mean.const ν 1)

theorem snd [SFinite μ] (hf : Mean μ f a) (ν : Measure Γ) [IsProbabilityMeasure ν] :
    Mean (ν.prod μ) (fun x => f x.2) a := by
  simpa only [one_mul] using (Mean.const ν 1).prod hf

theorem swap [SFinite μ] [SFinite ν] {f : Ω × Γ → ℝ} (h : Mean (μ.prod ν) f a) :
    Mean (ν.prod μ) (fun x => f x.swap) a :=
  ⟨Measure.measurePreserving_swap.integrable_comp h.integrable.aestronglyMeasurable
    |>.mpr h.integrable, (integral_prod_swap _).trans h.eq⟩

theorem nonneg (h : Mean μ f a) (h₀ : ∀ x, 0 ≤ f x) : 0 ≤ a := by
  rw [← h.eq]
  exact integral_nonneg h₀

end Mean
end ThreeSat
