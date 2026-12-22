module
public import Stationarity.Ascent
import all Stationarity.Ascent
public import Stationarity.Convex
import all Stationarity.Convex
@[expose] public section


/-!
Interface to the two-insertion calculation. SpectralData is a representation
of the second derivative, not a sign assertion about any score. Outside the
closed unit interval V may be extended arbitrarily. The theorem below keeps
all compensation terms inside the integral, even at a singular mode.
-/

open Set MeasureTheory
noncomputable section
namespace Stationarity

structure SpectralData (C : Curve) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [sf : SFinite μ]
  u : Ω → ℝ
  v : Ω → ℝ
  hu : Measurable u
  hv : Measurable v
  hu0 : ∀ᵐ x ∂μ, u x ≤ 0
  hv0 : ∀ᵐ x ∂μ, v x ≤ 0
  square : Integrable (fun x => (v x - u x)^2) μ
  rep : ∀ t ∈ Icc (0:ℝ) 1, C.V t = expPath μ u v t

attribute [instance] SpectralData.meas SpectralData.sf

namespace SpectralData
variable {C : Curve} (D : SpectralData C)

include D in
theorem nonneg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ C.V t := by
  rw [D.rep t ht]
  exact expPath_nonneg _ _ _ _

include D in
theorem convex : ConvexOn ℝ (Icc 0 1) C.V := by
  have hc := (exp_path_regular D.hu D.hv D.hu0 D.hv0 D.square).2
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [D.rep _ (hc.1 hx hy ha hb hab), D.rep _ hx, D.rep _ hy]
  exact hc.2 hx hy ha hb hab

theorem remainder_eq : C.remainder =
    ∫ x, Real.exp (D.v x) - Real.exp (D.u x) -
      (D.v x - D.u x) * Real.exp (D.u x) ∂D.μ := by
  rw [← exp_path_weighted D.hu D.hv D.hu0 D.hv0 D.square]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg ((1-t) * ·) (D.rep t ht)

theorem slope_eq : C.slope 1 - C.slope 0 =
    ∫ x, (Real.exp (D.v x) - Real.exp (D.u x)) * (D.v x - D.u x) ∂D.μ := by
  rw [← C.slope_change, ← exp_path_integral D.hu D.hv D.hu0 D.hv0 D.square]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact D.rep

include D in
theorem remainder_bound : C.remainder ≤ C.V 0 / 6 + (C.slope 1 - C.slope 0) / 3 := by
  rw [← C.slope_change]
  exact convex_remainder C.V C.continuous'' D.convex

end SpectralData

variable {ι : Type*} {d : ℕ} {r : ℝ} {w a c s : ι → ℝ} {Δ : ℝ}

/-- Lemma B.1 in the general form used by both endpoint comparisons and
the full update. The score change is a single compensated integral plus
an absolutely convergent signed series. -/
theorem comparison_formula (P : Comparison d r w a c s Δ) (D : SpectralData P.site) :
    Δ = (∫ x, Real.exp (D.v x) - Real.exp (D.u x) -
      (D.v x - D.u x) * Real.exp (D.u x) ∂D.μ) +
      ∑' i, r*w i*(gap d (s i) (a i) - gap d (s i) (c i)) := by
  rw [← D.remainder_eq, P.identity.tsum_eq]
  ring

end Stationarity

