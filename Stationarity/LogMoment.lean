module
public import MeasurePort
public import Stationarity.Calibration
import all Stationarity.Calibration
public import Stationarity.Ascent
import all Stationarity.Ascent
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section


/-!
# Controlling each mixed moment by the increase in logarithmic cost

This part of Proposition B.4 uses the physical prior and report as the
two coordinates of one calibrated law. The proof cancels an unbounded
linear term using conditional expectation and the prior inverse moment.
-/

open MeasureTheory Set
namespace Stationarity
noncomputable section

def logCost (u : ℝ) : ℝ := -Real.log (1-u)

def logIncrease (μ : Measure Square) : ℝ :=
  ∫ p, logCost p.2 - logCost p.1 ∂μ

def momentExcess (μ : Measure Square) (n l : ℕ) : ℝ :=
  mixedMoment μ n l - mixedMoment μ 0 (n+l)

private theorem deriv_logCost {t : ℝ} (ht : t < 1) :
    HasDerivAt logCost ((1-t)⁻¹) t := by
  have he := (((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht).ne').neg
  simpa only [logCost,neg_div,neg_neg,one_div] using! he

/-- Derive the pointwise tangent inequality from the bound on the ratio
of second derivatives. -/
theorem power_log_tangent {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : ∀ u ∈ Icc (0:ℝ) 1, (n:ℝ)*((n:ℝ)-1)*u^(n-2)*(1-u)^2 ≤ γ)
    {t y : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    y^n - t^n - (y-t) * ((n:ℝ) * t^(n-1)) ≤
      γ * (logCost y - logCost t - (y-t) * (1-t)⁻¹) := by
  let f (v : ℝ) := γ * logCost v - v^n
  let g (v : ℝ) := γ * (1-v)⁻¹ - (n:ℝ) * v^(n-1)
  let h (v : ℝ) := γ / (1-v)^2 - (n:ℝ) * ((n:ℝ)-1) * v^(n-2)
  have hd (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) : HasDerivAt f (g v) v :=
    ((deriv_logCost hv.2).const_mul γ).sub (hasDerivAt_pow n v)
  have he (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) : HasDerivAt g (h v) v := by
    have hu := ((((hasDerivAt_id' v).const_sub 1).inv (sub_pos.mpr hv.2).ne').const_mul γ).sub
      ((hasDerivAt_pow (n-1) v).const_mul (n:ℝ))
    convert! hu using 1
    unfold h
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, show n-1-1 = n-2 by omega]
    ring
  have hm (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) : 0 ≤ h v := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hv.2))).mpr (hγ v ⟨hv.1,hv.2.le⟩)
  have hcv : ConvexOn ℝ (Ico (0:ℝ) 1) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ico _ _)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).hasDerivWithinAt)
      (fun v hv => (he v (interior_subset hv)).hasDerivWithinAt)
      (fun v hv => hm v (interior_subset hv))
  have hs : g t * (y-t) ≤ f y - f t := by
    rcases lt_trichotomy t y with hlt | heq | hgt
    · have h1 := hcv.deriv_le_slope ht hy hlt (hd _ ht).differentiableAt
      rw [(hd _ ht).deriv, slope_def_field] at h1
      exact (le_div_iff₀ (sub_pos.mpr hlt)).mp h1
    · simp [heq]
    · have h1 := hcv.slope_le_deriv hy ht hgt (hd _ ht).differentiableAt
      rw [(hd _ ht).deriv, slope_def_field] at h1
      linarith only [(div_le_iff₀ (sub_pos.mpr hgt)).mp h1]
  dsimp only [f,g] at hs
  linarith only [hs]

variable {μ : Measure Square} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Integrability of the prior log cost follows from the inverse moment. -/
theorem prior_log_integrable (ht : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1:ℝ))⁻¹) μ) :
    Integrable (fun p : Square => logCost p.1) μ := by
  have hm : Measurable (fun p : Square => logCost p.1) :=
    (measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).log.neg
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ht] with p hp
  have h0 := sub_pos.mpr hp
  have hm := Real.log_nonpos h0.le (sub_le_self 1 p.1.property.1)
  rw [Real.norm_eq_abs, logCost, abs_of_nonneg (neg_nonneg.mpr hm), ← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h0)).trans (sub_le_self _ zero_le_one)

/-- The affine correction has zero expectation even for an unbounded,
integrable multiplier of the prior. -/
theorem affine_cancels (hc : Calibrated μ) {g : Square → ℝ}
    (hg : StronglyMeasurable[priorInfo] g) (hi : Integrable g μ) :
    Integrable (fun p : Square => ((p.2:ℝ) - p.1) * g p) μ ∧
    (∫ p : Square, ((p.2:ℝ) - p.1) * g p ∂μ) = 0 := by
  let X := fun p : Square => (p.2:ℝ)
  let x := fun p : Square => (p.1:ℝ)
  have hx : Continuous X := continuous_subtype_val.comp continuous_snd
  have hX : Integrable X μ := hx.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hXg : Integrable (X * g) μ := hi.mulByBounded hx.aestronglyMeasurable
    ⟨1,fun p => by simp only [X,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]; exact p.2.property.2⟩
  have hxg : Integrable (x * g) μ := hi.mulByBounded
    (continuous_subtype_val.comp continuous_fst).aestronglyMeasurable
    ⟨1,fun p => by simp only [x,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]; exact p.1.property.2⟩
  have he : (∫ p, (X * g) p ∂μ) = (∫ p, (x * g) p ∂μ) := by
    rw [← integral_condExp priorInfo_le]
    exact integral_congr_ae ((condExp_mul_of_stronglyMeasurable_right hg hXg hX).trans
      ((calibrated_condExp hc).mul (Filter.EventuallyEq.rfl : g =ᵐ[μ] g)))
  simp_rw [sub_mul]
  refine ⟨hXg.sub hxg, ?_⟩
  change (∫ p, (X*g) p - (x*g) p ∂μ) = 0
  rw [integral_sub hXg hxg,he,sub_self]

private def powerResidual (n : ℕ) (p : Square) : ℝ :=
  (p.2:ℝ)^n - (p.1:ℝ)^n - ((p.2:ℝ)-p.1) * ((n:ℝ)*(p.1:ℝ)^(n-1))

private theorem powerResidual_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Square) :
    0 ≤ powerResidual n p := by
  have he : powerResidual n p = gap (n-1) (p.2 : ℝ) (p.1 : ℝ) := by
    unfold gap powerResidual
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hi : (p.1:ℝ)^n = (p.1:ℝ)^(n-1) * p.1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hi]
    ring
  exact he.symm ▸ gap_nonneg (n-1) p.2.property.1 p.1.property.1

private theorem residual_integrable (n l : ℕ) :
    Integrable (fun p : Square => powerResidual n p * (p.1:ℝ)^l) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold powerResidual
  fun_prop

private theorem momentExcess_residual (hc : Calibrated μ) (n l : ℕ) :
    momentExcess μ n l =
    ∫ p : Square, powerResidual n p * (p.1:ℝ)^l ∂μ := by
  let g (p : Square) := ((n:ℝ)*(p.1:ℝ)^(n-1)) * (p.1:ℝ)^l
  have hg : StronglyMeasurable[priorInfo] g := by
    have hm : Measurable[priorInfo] (fun p : Square => (p.1:ℝ)) :=
      measurable_subtype_coe.comp (comap_measurable Prod.fst)
    exact ((measurable_const.mul (hm.pow_const (n-1))).mul (hm.pow_const l)).stronglyMeasurable
  have hi : Integrable g μ := (show Continuous g by unfold g; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨hl,he⟩ := affine_cancels hc hg hi
  let Y (p : Square) := (p.2:ℝ)^n * (p.1:ℝ)^l
  let T (p : Square) := (p.1:ℝ)^(n+l)
  have hy : Integrable Y μ := (show Continuous Y by unfold Y; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ht : Integrable T μ := (show Continuous T by unfold T; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hpt (p : Square) : powerResidual n p * (p.1:ℝ)^l =
      Y p - T p - ((p.2:ℝ)-p.1) * g p := by
    simp only [powerResidual, g, T, Y, pow_add]
    ring
  simp_rw [hpt]
  have hs : Integrable (fun p => Y p - T p) μ := hy.sub ht
  rw [integral_sub hs hl, he, sub_zero, integral_sub hy ht]
  simp only [momentExcess, mixedMoment, Y, T, pow_zero,one_mul]

/-- Every mixed moment gap is bounded by the gap without a prior factor. -/
theorem momentExcess_bounds (hc : Calibrated μ) {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    0 ≤ momentExcess μ n l ∧ momentExcess μ n l ≤ momentExcess μ n 0 := by
  rw [momentExcess_residual hc n l, momentExcess_residual hc n 0]
  constructor
  · exact integral_nonneg (fun p =>
      mul_nonneg (powerResidual_nonneg hn p) (pow_nonneg p.1.property.1 l))
  · apply integral_mono (residual_integrable n l) (residual_integrable n 0)
    intro p
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one p.1.property.1 p.1.property.2 (Nat.zero_le l))
      (powerResidual_nonneg hn p)

theorem log_moment_bound (hc : Calibrated μ) (ht : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hy : ∀ᵐ p ∂μ, (p.2:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1:ℝ))⁻¹) μ)
    (hl : Integrable (fun p : Square => logCost p.2) μ)
    {n : ℕ} (hn : 2 ≤ n) (l : ℕ) {γ : ℝ}
    (hγ : ∀ u ∈ Icc (0:ℝ) 1, (n:ℝ)*((n:ℝ)-1)*u^(n-2)*(1-u)^2 ≤ γ) :
    0 ≤ momentExcess μ n l ∧ momentExcess μ n l ≤ momentExcess μ n 0 ∧
      momentExcess μ n 0 ≤ γ * logIncrease μ := by
  have hb := momentExcess_bounds hc hn l
  refine ⟨hb.1, hb.2, ?_⟩
  let g (p : Square) := (1 - (p.1:ℝ))⁻¹
  have hg : StronglyMeasurable[priorInfo] g := by
    have hm : Measurable[priorInfo] (fun p : Square => (p.1:ℝ)) :=
      measurable_subtype_coe.comp (comap_measurable Prod.fst)
    exact (measurable_const.sub hm).inv.stronglyMeasurable
  obtain ⟨ha,he⟩ := affine_cancels hc hg hi
  have hd : Integrable (fun p : Square => logCost p.2 - logCost p.1) μ :=
    hl.sub (prior_log_integrable ht hi)
  have hz : (∫ p : Square, γ * (logCost p.2 - logCost p.1 - ((p.2:ℝ) - p.1) * g p) ∂μ) =
      γ * logIncrease μ := by
    rw [integral_const_mul, integral_sub hd ha, he, sub_zero, logIncrease]
  rw [momentExcess_residual hc, ← hz]
  apply integral_mono_ae (residual_integrable n 0) ((hd.sub ha).const_mul γ)
  filter_upwards [ht,hy] with p hp hq
  simpa only [powerResidual,g,pow_zero,mul_one,Pi.sub_apply] using
    power_log_tangent hn hγ ⟨p.1.property.1,hp⟩ ⟨p.2.property.1,hq⟩

end
end Stationarity
