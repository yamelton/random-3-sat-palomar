module
public import ThreeSat.Bands.Growth
import all ThreeSat.Bands.Growth
@[expose] public section


/-! Quadrature with an integrable, frequency-dependent envelope. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

variable {A : Densities} {X : Type} [MeasurableSpace X] {B : Band X}
   {g f : X → ℝ} {a D : ℝ}

theorem sliced (hm : Measurable f) (hi : Integrable f B.law) (j : ℕ) :
    Integrable (fun x => B.weight j x*f (B.loc j x)) := by
  have hh := hi.mono_measure (Measure.le_sum B.row j)
  rw [Band.row,integrable_map_measure hm.aestronglyMeasurable (B.loc_m j).aemeasurable,
    integrable_withDensity_iff_integrable_smul (B.w_m j)] at hh
  exact hh

theorem variable_rule (hm : Measurable g) (hi : Integrable g B.law)
    (hf : Measurable f) (hw : Mean B.law f a)
    (hs : ∀ j, Rule D (fun x => B.weight j x*g (B.loc j x))
      (toll width D * ∫ x, B.weight j x*f (B.loc j x))) :
    Tested D (fun j x => B.weight j x*g (B.loc j x)) (∫ x, g x ∂B.law) (toll width D*a) := by
  apply Tested.band hm hi hs _ le_rfl
  rw [← hw.eq]
  exact ((hasSum_integral_measure (μ := B.row) hw.integrable).congr_fun
    (fun j => (B.row_eval j hf).symm)).mul_left _

theorem right_rule (ha : Canonical A) (hd : 0 < D)
    {g f : Rear → ℝ} (hm : Measurable g) (hi : Integrable g (bottomBand A).law)
    (hf : Measurable f) (hw : Mean (bottomBand A).law f a)
    (he : ∀ j, ∃ v : ℂ → ℂ, Controlled v ∧ (∀ x : ℝ, v x = g (Spectrum.tail j x)) ∧
      ∀ u : ℝ, |u| = width → ∀ x : ℝ, ‖v (Mesh.line u x)‖ ≤ f (Spectrum.tail j x)) :
    Tested D (fun j x => denominator A j x*g (Spectrum.tail j x))
      (∫ t, g t ∂(bottomBand A).law) (toll width D*a) := by
  apply variable_rule (B:=bottomBand A) hm hi hf hw
  intro j
  obtain ⟨v,hv,hz,hb⟩ := he j
  have hh := sliced (B:=bottomBand A) hf hw.integrable j
  change Integrable (fun x => denominator A j x*f (Spectrum.tail j x)) at hh
  change Rule D (fun x => denominator A j x*g (Spectrum.tail j x))
    (toll width D * ∫ x, denominator A j x*f (Spectrum.tail j x))
  simp only [ha.rows] at hh ⊢
  exact close_rule width_pos le_rfl hd hv.diff hv.grows
    (fun x _ => by rw [kernel_val,hz,Complex.ofReal_mul]) hh hb

theorem normalize (ha : Canonical A) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    numerator A j x * ‖divisor j x‖ = Mesh.scale j*density (Mesh.mode j) x := by
  have he := congrArg (fun z : ℂ => ‖z‖) (ha.top j hx)
  have hn : 0 ≤ numerator A j x := (topBand A).pos j x
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,
    Real.norm_of_nonneg (scale_pos j).le,Real.norm_of_nonneg (density_nn _ _)] using he

theorem left_rule (ha : Canonical A) (hd : 0 < D)
    {g f : Front → ℝ} (hm : Measurable g) (hi : Integrable g (topBand A).law)
    (hf : Measurable f) (hw : Mean (topBand A).law f a)
    (he : ∀ j, ∃ v : ℂ → ℂ, Controlled v ∧
      (∀ x : ℝ, x ≠ 0 → v x * divisor j x = g (Spectrum.root j x)) ∧
      ∀ u : ℝ, |u| = width → ∀ x : ℝ,
      ‖v (Mesh.line u x)‖ * ‖divisor j x‖ ≤ f (Spectrum.root j x)) :
    Tested D (fun j x => numerator A j x*g (Spectrum.root j x))
      (∫ t, g t ∂(topBand A).law) (toll width D*a) := by
  apply variable_rule (B:=topBand A) hm hi hf hw
  intro j
  obtain ⟨v,hv,hz,hb⟩ := he j
  have hh := sliced (B:=topBand A) hf hw.integrable j
  change Integrable (fun x => numerator A j x*f (Spectrum.root j x)) at hh
  change Rule D (fun x => numerator A j x*g (Spectrum.root j x))
    (toll width D * ∫ x, numerator A j x*f (Spectrum.root j x))
  let w (x : ℝ) := Mesh.scale j*f (Spectrum.root j x)/‖divisor j x‖
  have hw' : (fun x => numerator A j x*f (Spectrum.root j x)) =ᵐ[volume]
      (fun x => density (Mesh.mode j) x*w x) := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    dsimp only [w]
    have hn := norm_ne_zero_iff.mpr (divisor_real j hx)
    field_simp
    linear_combination f (Spectrum.root j x)*normalize ha j hx
  rw [integral_congr_ae hw']
  refine close_rule_ae width_pos le_rfl hd (hv.diff.const_mul (Mesh.scale j:ℂ))
    (hv.grows.scale _) ?_ (hh.congr hw') ?_
  · intro x hx
    rw [kernel_val,Complex.ofReal_mul,← hz x hx]
    linear_combination -v x * ha.top j hx
  intro u hu x hx
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_pos j).le]
  apply (le_div_iff₀ (norm_pos_iff.mpr (divisor_real j hx))).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb u hu x) (scale_pos j).le

end ThreeSat.Bands
