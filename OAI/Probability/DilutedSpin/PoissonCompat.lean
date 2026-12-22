module
/-
Copyright (c) 2024 Josha Dekker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josha Dekker, Etienne Marion, Hanzhang Cheng

Selected results from mathlib v4.34.1, Probability/Distributions/Poisson/Basic.
Reworked for mathlib v4.24.0, whose Poisson law is a PMF.
-/
public import Mathlib
@[expose] public section


open MeasureTheory Real
open scoped NNReal ENNReal Nat Convolution

namespace ProbabilityTheory

lemma poissonMeasure_singleton (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {n} = ENNReal.ofReal (exp (-r) * r ^ n / (n)!) := by
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  rfl

lemma poissonMeasure_real_singleton (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n} = exp (-r) * r ^ n / (n)! := by
  rw [measureReal_def, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

lemma hasSum_one_poissonMeasure (r : ℝ≥0) : HasSum (fun n ↦ exp (-r) * r ^ n / (n)!) 1 :=
  poissonPMFRealSum r

variable {E : Type*} [NormedAddCommGroup E]

lemma integrable_poissonMeasure_iff {r : ℝ≥0} {f : ℕ → E} :
    Integrable f (poissonMeasure r) ↔ Summable (fun n ↦ exp (-r) * r ^ n / (n)! * ‖f n‖) := by
  have hm : AEStronglyMeasurable f (poissonMeasure r) := by
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨(measurable_of_countable f).aemeasurable,
       Set.range f, (Set.countable_range f).isSeparable, ae_of_all _ fun n => ⟨n, rfl⟩⟩
  rw [Integrable, and_iff_right hm, hasFiniteIntegral_iff_norm, lintegral_countable']
  simp_rw [poissonMeasure_singleton, mul_comm (ENNReal.ofReal ‖f _‖),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ exp (-(r : ℝ)) * r ^ (_ : ℕ) / (_ : ℕ)!)]
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ exp (-(r : ℝ)) * r ^ (_ : ℕ) / (_ : ℕ)! * ‖f _‖)] using ENNReal.summable_toReal h.ne
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h]
    exact ENNReal.ofReal_lt_top

variable [NormedSpace ℝ E]

lemma hasSum_integral_poissonMeasure [CompleteSpace E] {r : ℝ≥0} {f : ℕ → E}
    (hf : Integrable f (poissonMeasure r)) :
    HasSum (fun n ↦ (exp (-r) * r ^ n / (n)!) • f n) (∫ n, f n ∂poissonMeasure r) := by
  rw [integral_countable' hf]
  simp_rw [poissonMeasure_real_singleton]
  apply Summable.hasSum
  apply Summable.of_norm
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ exp (-(r : ℝ)) * r ^ (_ : ℕ) / (_ : ℕ)!)]
  exact integrable_poissonMeasure_iff.mp hf

lemma integral_poissonMeasure' [CompleteSpace E] {r : ℝ≥0} {f : ℕ → E}
    (hf : Integrable f (poissonMeasure r)) :
    ∫ n, f n ∂poissonMeasure r = ∑' n, (exp (-r) * r ^ n / (n)!) • f n :=
  (hasSum_integral_poissonMeasure hf).tsum_eq.symm

lemma integral_poissonMeasure [FiniteDimensional ℝ E] (r : ℝ≥0) (f : ℕ → E) :
    ∫ n, f n ∂poissonMeasure r = ∑' n, (exp (-r) * r ^ n / (n)!) • f n := by
  by_cases hf : Integrable f (poissonMeasure r)
  · exact integral_poissonMeasure' hf
  rw [integral_undef hf]
  symm
  apply tsum_eq_zero_of_not_summable
  intro h
  apply hf
  rw [integrable_poissonMeasure_iff]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ exp (-(r : ℝ)) * r ^ (_ : ℕ) / (_ : ℕ)!)] using h.norm

section CharFun
open Complex

lemma charFun_map_cast_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t =
      cexp (r * (cexp (t * I) - 1)) := by
  rw [charFun_apply, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    integral_poissonMeasure r]
  simp_rw [RCLike.inner_apply', conj_trivial]
  calc ∑' a, (rexp (-r) * r ^ a / a ! : ℝ) * cexp ((a * t : ℝ) * I)
  _ = ∑' a, (rexp (-r)) * ((r * cexp (t * I)) ^ a / a !) := by
      congr 1 with a
      push_cast
      rw [mul_pow, ← Complex.exp_nat_mul]
      ring_nf
  _ = (rexp (-r)) * ∑' a, ((r * cexp (t * I)) ^ a / a !) := tsum_mul_left
  _ = (rexp (-r)) * cexp (r * cexp (t * I)) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ℂ (r * cexp (t * I))).tsum_eq, ← Complex.exp_eq_exp_ℂ]
  _ = cexp (r * (cexp (t * I) - 1)) := by
      rw [ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf
end CharFun

private theorem map_cast_poissonMeasure_conv_real (r₁ r₂ : ℝ≥0) :
    (poissonMeasure r₁).map (Nat.cast : ℕ → ℝ) ∗ (poissonMeasure r₂).map (Nat.cast : ℕ → ℝ)
      = (poissonMeasure (r₁+r₂)).map (Nat.cast : ℕ → ℝ) := by
  apply Measure.ext_of_charFun
  ext t
  simp only [charFun_conv, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem poissonMeasure_conv_poissonMeasure (r₁ r₂ : ℝ≥0) :
    poissonMeasure r₁ ∗ poissonMeasure r₂ = poissonMeasure (r₁ + r₂) := by
  have hi : MeasurableEmbedding (Nat.cast : ℕ → ℝ) :=
    ⟨Nat.cast_injective, measurable_of_countable _, fun s _ => (Set.to_countable s).image _ |>.measurableSet⟩
  have hinj : Function.Injective (Measure.map (Nat.cast : ℕ → ℝ)) := by
    intro μ ν hm
    ext s hs
    have hh := congrArg (fun m : Measure ℝ => m ((Nat.cast : ℕ → ℝ) '' s)) hm
    simp only [Measure.map_apply hi.measurable (hi.measurableSet_image' hs),
      Set.preimage_image_eq _ hi.injective] at hh
    exact hh
  apply hinj
  rw [← Nat.coe_castAddMonoidHom, Measure.map_conv_addMonoidHom _ (by fun_prop)]
  exact map_cast_poissonMeasure_conv_real _ _

theorem IndepFun.hasLaw_add_poissonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r₁ r₂ : ℝ≥0} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (poissonMeasure r₁) P)
    (hY : HasLaw Y (poissonMeasure r₂) P) :
    HasLaw (X + Y) (poissonMeasure (r₁ + r₂)) P := by
  rw [← poissonMeasure_conv_poissonMeasure]
  exact hXY.hasLaw_add hX hY

end ProbabilityTheory
