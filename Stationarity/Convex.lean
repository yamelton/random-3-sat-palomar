module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section


/-!
# An integral estimate for the second variation

The weighted integral is bounded by the secant through 0 and 2/3.
The subsequent results apply to the actual continuum of nonpositive
exponents provided their difference is square integrable.
-/

open MeasureTheory Set

namespace Stationarity
noncomputable section

/-- On either side of 2/3 convexity controls the error in the opposite direction. -/
private theorem secant_bound (V : ℝ → ℝ) (hconv : ConvexOn ℝ (Icc 0 1) V)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * V t ≤ (1/3) * V t + (2/3) * V 0 +
      (2/3 * slope V 0 (2/3) - V 0) * t - slope V 0 (2/3) * t^2 := by
  have ha : (2/3:ℝ) ∈ (Icc (0:ℝ) 1 \ {0}) := by norm_num
  have hm := hconv.slope_mono (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact le_of_eq (by ring)
  have ht' : t ∈ (Icc (0:ℝ) 1 \ {0}) := ⟨ht, h0.ne'⟩
  have e : slope V 0 t * t = V t - V 0 := by
    rw [slope_def_field, sub_zero, div_mul_cancel₀ _ h0.ne']
  rcases le_total t (2/3) with htt | htt
  · have h := mul_le_mul_of_nonneg_right (hm ht' ha htt) h0.le
    rw [e] at h
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr htt)]
  · have h := mul_le_mul_of_nonneg_right (hm ha ht' htt) h0.le
    rw [e] at h
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr htt)]

/-- Proposition B.4. The integral of the affine error term vanishes. -/
theorem convex_remainder (V : ℝ → ℝ) (hcont : ContinuousOn V (Icc 0 1))
    (hconv : ConvexOn ℝ (Icc 0 1) V) :
    (∫ t in (0:ℝ)..1, (1 - t) * V t) ≤ V 0 / 6 + (∫ t in (0:ℝ)..1, V t) / 3 := by
  let m := slope V 0 (2/3)
  have h₀ : IntervalIntegrable (fun t => (1 - t) * V t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((continuousOn_const.sub continuousOn_id).mul hcont)
  have h₁ : IntervalIntegrable (fun t => (1/3:ℝ) * V t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.mul hcont)
  have h₂ : IntervalIntegrable (fun _ : ℝ => (2/3:ℝ) * V 0) volume 0 1 :=
    intervalIntegrable_const
  have h₃ : IntervalIntegrable (fun t : ℝ => (2/3*m - V 0) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun t : ℝ => m * t^2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on zero_le_one h₀
    (((h₁.add h₂).add h₃).sub h₄) (fun _ ht => secant_bound V hconv ht)).trans ?_
  rw [intervalIntegral.integral_sub ((h₁.add h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  exact le_of_eq (by ring)


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v : Ω → ℝ}

/-- The integrand in the second derivative in the two-insertion formula. -/
def expKernel (u v : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  Real.exp ((1 - t) * u x + t * v x) * (v x - u x)^2

/-- The mixture may be taken over an infinite measure. -/
def expPath (μ : Measure Ω) (u v : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ x, expKernel u v t x ∂μ

omit [MeasurableSpace Ω] in
theorem expKernel_nonneg (u v : Ω → ℝ) (t : ℝ) (x : Ω) :
    0 ≤ expKernel u v t x :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem expPath_nonneg (μ : Measure Ω) (u v : Ω → ℝ) (t : ℝ) :
    0 ≤ expPath μ u v t :=
  MeasureTheory.integral_nonneg (expKernel_nonneg u v t)

omit [MeasurableSpace Ω] in
theorem expKernel_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : Ω}
    (hu : u x ≤ 0) (hv : v x ≤ 0) :
    ‖expKernel u v t x‖ ≤ (v x - u x)^2 := by
  rw [Real.norm_of_nonneg (expKernel_nonneg ..)]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hu)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hv)))

theorem expKernel_integrable (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Integrable (expKernel u v t) μ := by
  refine hs.mono' ?_ ?_
  · have hm : Measurable (expKernel u v t) := by
      unfold expKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [hu0, hv0] with x hx hy using expKernel_bound ht hx hy

/-- Measurability and the unweighted square difference suffice for continuity
and convexity of the second variation on the entire closed segment. -/
theorem exp_path_regular (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ) :
    ContinuousOn (expPath μ u v) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) (expPath μ u v) := by
  have hi := fun {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) =>
    expKernel_integrable hu hv hu0 hv0 hs ht
  constructor
  · refine continuousOn_of_dominated (F := expKernel u v)
      (fun _ ht => (hi ht).aestronglyMeasurable) ?_ hs ?_
    · intro t ht
      filter_upwards [hu0, hv0] with x hx hy using expKernel_bound ht hx hy
    · exact Filter.Eventually.of_forall fun x => by
        unfold expKernel
        fun_prop
  · refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ Icc (0:ℝ) 1 :=
      (convex_Icc 0 1) hx hy ha hb hab
    unfold expPath
    simp only [smul_eq_mul] at hz ⊢
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul b,
      ← MeasureTheory.integral_add ((hi hx).const_mul a) ((hi hy).const_mul b)]
    refine MeasureTheory.integral_mono (hi hz)
      (((hi hx).const_mul a).add ((hi hy).const_mul b)) ?_
    intro z
    have hc := convexOn_exp.2
      (mem_univ ((1-x)*u z + x*v z)) (mem_univ ((1-y)*u z + y*v z)) ha hb hab
    simp only [smul_eq_mul] at hc
    have he : a * ((1-x)*u z + x*v z) + b * ((1-y)*u z + y*v z) =
        (1 - (a*x + b*y)) * u z + (a*x + b*y) * v z := by
      linarith only [congrArg (fun r : ℝ => r * u z) hab]
    rw [he] at hc
    unfold expKernel
    dsimp only
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (v z - u z))]


/-- The domination for the product of interval and spectral measures.
This is the Fubini hypothesis, proved here even for unbounded mode weights. -/
theorem expKernel_prod_integrable (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ)
    {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (Function.uncurry (fun t x => w t * expKernel u v t x))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  have hi : Integrable (fun t => ‖w t‖) ν :=
    (hw.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (hi.mul_prod hs).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have hm := hw.measurable
    unfold Function.uncurry expKernel
    fun_prop
  · have ht : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have h₁ : ∀ᵐ p ∂ν.prod μ, u p.2 ≤ 0 := Measure.quasiMeasurePreserving_snd.ae hu0
    have h₂ : ∀ᵐ p ∂ν.prod μ, v p.2 ≤ 0 := Measure.quasiMeasurePreserving_snd.ae hv0
    filter_upwards [ht, h₁, h₂] with p hp hx hy
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_left (expKernel_bound ⟨hp.1.le, hp.2⟩ hx hy) (norm_nonneg _)

/-- No division by the exponent difference, so equal exponents are included. -/
theorem exp_affine_primitive (a b u₀ v₀ : ℝ) :
    (∫ t in (0:ℝ)..1, (a - b * t) *
      (Real.exp ((1 - t)*u₀ + t*v₀) * (v₀ - u₀)^2)) =
    Real.exp v₀ * (b + (a - b)*(v₀ - u₀)) -
    Real.exp u₀ * (b + a*(v₀ - u₀)) := by
  let f := fun t : ℝ => Real.exp ((1 - t)*u₀ + t*v₀) * (b + (a-b*t)*(v₀-u₀))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)]
  · simp [f]
  · intro t _
    have ht := hasDerivAt_id' t
    have h₁ := ((((ht.const_sub 1).mul_const u₀).add (ht.mul_const v₀))).exp
    have h₂ := ((((ht.const_mul b).const_sub a).mul_const (v₀-u₀))).const_add b
    change HasDerivAt f _ _
    convert h₁.mul h₂ using 1
    simp only [Pi.add_apply]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _


/-- Fubini with an affine weight. The compensation terms stay inside the
integral, since the total mass of the spectral measure need not be finite. -/
theorem exp_path_affine [SFinite μ] (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ) (a b : ℝ) :
    (∫ t in (0:ℝ)..1, (a - b * t) * expPath μ u v t) =
    ∫ x, Real.exp (v x) * (b + (a - b)*(v x - u x)) -
      Real.exp (u x) * (b + a*(v x - u x)) ∂μ := by
  have hi := expKernel_prod_integrable hu hv hu0 hv0 hs
    (w := fun t => a - b * t) (by fun_prop)
  unfold expPath
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hi]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact exp_affine_primitive a b (u x) (v x)

/-- The weighted Taylor term used in Proposition B.4. -/
theorem exp_path_weighted [SFinite μ] (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ) :
    (∫ t in (0:ℝ)..1, (1 - t) * expPath μ u v t) =
    ∫ x, Real.exp (v x) - Real.exp (u x) - (v x - u x) * Real.exp (u x) ∂μ := by
  have h := exp_path_affine hu hv hu0 hv0 hs 1 1
  simp only [one_mul] at h
  refine h.trans (MeasureTheory.integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun x => by ring

/-- The change of slope along the same segment. -/
theorem exp_path_integral [SFinite μ] (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ) :
    (∫ t in (0:ℝ)..1, expPath μ u v t) =
    ∫ x, (Real.exp (v x) - Real.exp (u x)) * (v x - u x) ∂μ := by
  have h := exp_path_affine hu hv hu0 hv0 hs 1 0
  simp only [one_mul, zero_mul, sub_zero, zero_add] at h
  refine h.trans (MeasureTheory.integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun x => by ring


/-- The nonnegative Fourier remainder with the sharp two endpoint weights. -/
theorem exp_remainder_bounds [SFinite μ] (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ᵐ x ∂μ, u x ≤ 0) (hv0 : ∀ᵐ x ∂μ, v x ≤ 0)
    (hs : Integrable (fun x => (v x - u x)^2) μ) :
    (∫ x, Real.exp (v x) - Real.exp (u x) - (v x - u x) * Real.exp (u x) ∂μ)
      ∈ Icc 0 (expPath μ u v 0 / 6 +
          (∫ x, (Real.exp (v x) - Real.exp (u x)) * (v x - u x) ∂μ) / 3) := by
  rw [← exp_path_weighted hu hv hu0 hv0 hs, ← exp_path_integral hu hv hu0 hv0 hs]
  obtain ⟨hc, hvx⟩ := exp_path_regular hu hv hu0 hv0 hs
  exact ⟨intervalIntegral.integral_nonneg zero_le_one
      (fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (expPath_nonneg μ u v t)),
    convex_remainder _ hc hvx⟩

end
end Stationarity
