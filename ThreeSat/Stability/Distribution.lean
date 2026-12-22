module
public import ThreeSat.Stability.Coefficients
import all ThreeSat.Stability.Coefficients
@[expose] public section


/-! A probability law of independent fields and its variable message law. -/

open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

abbrev Factor := Ioc (0:ℝ) 1
abbrev Msg := Ico (0:ℝ) 1
abbrev Pair := Factor × Factor

def U (p : Pair) : ℝ := root p.1 p.2
def W (p : Pair) : ℝ := root p.2 p.1

theorem legal (p : Pair) : Legal (U p) (W p) := legal_root p.1.property p.2.property

def message (p : Pair) : Msg := ⟨U p,(legal p).first⟩

@[fun_prop] theorem U_measurable : Measurable U := by unfold U root norm; fun_prop
@[fun_prop] theorem W_measurable : Measurable W := by unfold W root norm; fun_prop
@[fun_prop] theorem message_measurable : Measurable message :=
  U_measurable.subtype_mk

def moment (ν : Measure Msg) (j : ℕ) := ∫ v : Msg, (v:ℝ)^j ∂ν
def avg (μ : Measure Factor) := ∫ x : Factor, (x:ℝ) ∂μ
def secondMoment (μ : Measure Factor) := ∫ x : Factor, (x:ℝ)^2 ∂μ

/-- Structural data of the stationary process. The extra moment estimates
used to verify the two stability inequalities are kept separate. -/
structure Data where
  μ : Measure Factor
  ν : Measure Msg
  [pμ : IsProbabilityMeasure μ]
  [pν : IsProbabilityMeasure ν]
  fixed : (μ.prod μ).map message = ν
  finite : Integrable (fun x : Msg => (1-(x:ℝ))⁻¹) ν
  inv : (∫ x : Msg, (1-(x:ℝ))⁻¹ ∂ν) ≤ 14/3

attribute [instance] Data.pμ Data.pν

/-- Only the numerical verification uses these tighter moment enclosures. -/
class Data.Bounds (P : Data) : Prop where
  caps : MomentBounds (moment P.ν)
  fields : FieldBounds (avg P.μ) (secondMoment P.μ)

theorem Data.caps (P : Data) [hb : P.Bounds] : MomentBounds (moment P.ν) := hb.caps
theorem Data.fields (P : Data) [hb : P.Bounds] : FieldBounds (avg P.μ) (secondMoment P.μ) :=
  hb.fields

theorem int_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1) (j : ℕ) :
    Integrable (fun x => f x ^ j) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (by fun_prop) (ae_of_all _ ?_)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hr x).1 _)]
  exact pow_le_one₀ (hr x).1 (hr x).2

theorem int_factor (μ : Measure Factor) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (fun x : Factor => (x:ℝ)^j) μ :=
  int_pow measurable_subtype_coe (fun x => Ioc_subset_Icc_self x.property) j

theorem int_message (ν : Measure Msg) [IsFiniteMeasure ν] (j : ℕ) :
    Integrable (fun x : Msg => (x:ℝ)^j) ν :=
  int_pow measurable_subtype_coe (fun x => Ico_subset_Icc_self x.property) j

theorem moment_nonneg (ν : Measure Msg) (j : ℕ) : 0 ≤ moment ν j :=
  integral_nonneg (fun x => pow_nonneg x.2.1 _)

theorem moment_anti (ν : Measure Msg) [IsFiniteMeasure ν] : Antitone (moment ν) := by
  intro i j hij
  exact integral_mono (int_message ν j) (int_message ν i)
    (fun x => pow_le_pow_of_le_one x.2.1 x.2.2.le hij)

theorem int_swap {μ : Measure Factor} [SFinite μ] {f : Pair → ℝ}
    (h : Integrable f (μ.prod μ)) :
    Integrable (fun p : Pair => f p.swap) (μ.prod μ) :=
  Measure.measurePreserving_swap.integrable_comp h.aestronglyMeasurable |>.mpr h

theorem avg_fst (μ : Measure Factor) [IsProbabilityMeasure μ] (f : Factor → ℝ) :
    (∫ p : Pair, f p.1 ∂μ.prod μ) = ∫ x, f x ∂μ := by
  simpa using integral_prod_mul (μ := μ) (ν := μ) f (fun _ => (1:ℝ))

theorem avg_snd (μ : Measure Factor) [IsProbabilityMeasure μ] (f : Factor → ℝ) :
    (∫ p : Pair, f p.2 ∂μ.prod μ) = ∫ x, f x ∂μ := by
  simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ => (1:ℝ)) f

namespace Data
variable (P : Data)

abbrev law := P.μ.prod P.μ

theorem int_u (j : ℕ) : Integrable (fun p : Pair => U p ^ j) P.law :=
  int_pow U_measurable (fun p => Ico_subset_Icc_self (legal p).first) j

theorem avg_u (j : ℕ) : (∫ p, U p ^ j ∂P.law) = moment P.ν j := by
  rw [moment, ← P.fixed, integral_map message_measurable.aemeasurable (by fun_prop)]
  rfl

theorem inv_int : Integrable (fun p : Pair => (1-U p)⁻¹) P.law := by
  have he := P.finite
  rw [← P.fixed, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) message_measurable.aemeasurable] at he
  exact he

theorem inv_le : (∫ p, (1-U p)⁻¹ ∂P.law) ≤ 14/3 := by
  have he := P.inv
  rw [← P.fixed, integral_map message_measurable.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at he
  exact he

end Data
end ThreeSat.Stability
