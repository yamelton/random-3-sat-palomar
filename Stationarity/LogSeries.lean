module
public import Stationarity.LogMoment
import all Stationarity.LogMoment
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section


/-!
# The exact logarithmic series and the scalar curvature maximum

The two nonnegative series for the prior and the posterior are integrated
separately. Their first powers cancel by calibration.
-/
open MeasureTheory Set
namespace Stationarity
noncomputable section

private theorem integrated_log_series {μ : Measure Square} {X : Square → ℝ}
    (hX : Continuous X) (hn : ∀ p, 0 ≤ X p) (ht : ∀ᵐ p ∂μ, X p < 1)
    (hi : Integrable (fun p => logCost (X p)) μ) :
    HasSum (fun m : ℕ => (∫ p, (X p)^(m+1) ∂μ) / ((m:ℝ)+1))
      (∫ p, logCost (X p) ∂μ) := by
  let f (m : ℕ) (p : Square) := X p ^ (m+1) / ((m:ℝ)+1)
  have he : ∀ᵐ p ∂μ, HasSum (fun m => f m p) (logCost (X p)) := by
    filter_upwards [ht] with p hp
    exact Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg (hn p)).trans_lt hp)
  have hb (m : ℕ) : ∀ᵐ p ∂μ, ‖f m p‖ ≤ f m p := by
    apply Filter.Eventually.of_forall
    intro p
    exact (Real.norm_of_nonneg (div_nonneg (pow_nonneg (hn p) _) (by positivity))).le
  have hi' : Integrable (fun p => ∑' m, f m p) μ :=
    hi.congr (he.mono fun _ h => h.tsum_eq.symm)
  have hs := hasSum_integral_of_dominated_convergence (F := f) f
    (fun m => ((hX.pow (m+1)).div_const _).aestronglyMeasurable) hb
    (he.mono fun _ h => h.summable) hi' he
  exact hs.congr_fun (fun _ => (integral_div _ _).symm)

theorem logIncrease_series {μ : Measure Square} [IsProbabilityMeasure μ]
    (hc : Calibrated μ) (ht : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hy : ∀ᵐ p ∂μ, (p.2:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1:ℝ))⁻¹) μ)
    (hl : Integrable (fun p : Square => logCost p.2) μ) :
    HasSum (fun m : ℕ => momentExcess μ (m+2) 0 / ((m:ℝ)+2)) (logIncrease μ) := by
  have ht' := prior_log_integrable ht hi
  have hyS := integrated_log_series (X := fun p : Square => p.2)
    (continuous_subtype_val.comp continuous_snd) (fun p => p.2.property.1) hy hl
  have htS := integrated_log_series (X := fun p : Square => p.1)
    (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property.1) ht ht'
  have hh : HasSum (fun m : ℕ => momentExcess μ (m+1) 0 / ((m:ℝ)+1)) (logIncrease μ) := by
    rw [logIncrease, integral_sub hl ht']
    apply (hyS.sub htS).congr_fun
    intro m
    simp only [momentExcess, mixedMoment, pow_zero, mul_one, one_mul, Nat.add_zero, sub_div]
  have h0 : momentExcess μ 1 0 = 0 := by
    simp only [momentExcess, hc 0, Nat.add_zero, sub_self]
  have hs := (hasSum_nat_add_iff' 1).2 hh
  simpa only [Finset.sum_range_one, zero_add, h0, zero_div, sub_zero, Nat.cast_add,
    Nat.cast_one, show ∀ x : ℝ, x + 1 + 1 = x + 2 by intro x; ring] using hs

def logGamma (n : ℕ) : ℝ := 4 * (1 - 1/(n:ℝ)) * (1 - 2/(n:ℝ))^(n-2)

private theorem maximizer_of_power {m : ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    u^m * (1-u)^2 ≤ (1-2/((m:ℝ)+2))^m * (1-(1-2/((m:ℝ)+2)))^2 := by
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, div_self (by norm_num : (2:ℝ) ≠ 0),
      sub_self, sub_zero]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1) 2
  | succ k =>
    let t := 1 - 2 / (((k+1:ℕ):ℝ) + 2)
    let f (x : ℝ) := x^(k+1) * (1-x)^2
    let d (x : ℝ) :=
      x^k * (1-x) * ((((k+1:ℕ):ℝ)+2) * (t-x))
    have ht : t ∈ Icc (0:ℝ) 1 := by
      have h : 0 < ((k+1:ℕ):ℝ) + 2 := by positivity
      refine ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr ?_), sub_le_self _ (by positivity)⟩
      rw [one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hd (x : ℝ) : HasDerivAt f (d x) x := by
      have hs := (hasDerivAt_pow (k+1) x).mul (((hasDerivAt_id' x).const_sub 1).pow 2)
      convert hs using 1
      unfold d t
      simp only [Nat.succ_sub_one, pow_succ, Pi.pow_apply, Pi.mul_apply]
      field_simp
      ring
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    change f u ≤ f t
    rcases le_total u t with hut|htu
    · have hmon : MonotoneOn f (Icc 0 t) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt)
        intro x hx
        have hI : x ∈ Icc 0 t := interior_subset hx
        exact mul_nonneg (mul_nonneg (pow_nonneg hI.1 _) (sub_nonneg.mpr (hI.2.trans ht.2)))
          (mul_nonneg (by positivity) (sub_nonneg.mpr hI.2))
      exact hmon ⟨hu.1,hut⟩ ⟨ht.1,le_rfl⟩ hut
    · have hanti : AntitoneOn f (Icc t 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt)
        intro x hx
        have hI : x ∈ Icc t 1 := interior_subset hx
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg (ht.1.trans hI.1) _) (sub_nonneg.mpr hI.2))
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hI.1))
      exact hanti ⟨le_rfl,ht.2⟩ ⟨htu,hu.2⟩ htu

/-- This includes the case n = 2, using the ordinary convention for a
zeroth power. -/
theorem logGamma_bound {n : ℕ} (hn : 2 ≤ n) : ∀ u ∈ Icc (0:ℝ) 1,
    (n:ℝ)*((n:ℝ)-1)*u^(n-2)*(1-u)^2 ≤ logGamma n := by
  intro u hu
  have hp : (0:ℝ) < n := by exact_mod_cast (show (0:ℕ) < n by omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℕ) ≤ n by omega)
  have hh := maximizer_of_power (m := n-2) hu
  rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_add_cancel] at hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le (sub_nonneg.mpr h1))).trans_eq ?_
  unfold logGamma
  rw [sub_sub_cancel]
  field_simp
  ring

end
end Stationarity
