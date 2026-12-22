module
public import Unified.QuotientBackground
import all Unified.QuotientBackground
@[expose] public section


/-! Site positivity from a single moment of the two sign rows. -/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval
open Stationarity Stationarity.Signs

theorem intensity_zero (w : Intensity) : moments w.val 0 = 0 ↔ w.val = 0 := by
  constructor
  · intro h
    have hi : Integrable (fun x : I => (x : ℝ)) w.val :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hz : (fun x : I => (x : ℝ)) =ᵐ[w.val] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => x.2.1) hi).mp (by simpa [moments] using h)
    apply moments_determinate w.property.2.1 (by simp)
    funext n
    rw [moments, moments, integral_zero_measure]
    apply integral_eq_zero_of_ae
    refine hz.mono fun x hx => ?_
    change (x : ℝ) = 0 at hx
    simp [hx]
  · intro h
    simp [moments, h]

theorem Background.positive (b : Background) (w : Intensity)
    (h : (∫ z, (z.1 : ℝ) * (z.2 : ℝ) ∂b.μ) = (1 - Real.exp (-moments w.val 0))^2) :
    0 < b.mean ↔ w.val ≠ 0 := by
  let f (z : Square) := (z.1 : ℝ) * (z.2 : ℝ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := b.μ) (HasCompactSupport.of_compactSpace _)
  have nn : 0 ≤ᵐ[b.μ] fun z => -Real.log (Z z) := b.safe.mono fun z hz =>
    neg_nonneg.mpr (Real.log_nonpos (Background.limits z hz).1.le (Background.limits z hz).2.1)
  have he : b.mean = 0 ↔ (∫ z, f z ∂b.μ) = 0 := by
    rw [Background.mean, integral_eq_zero_iff_of_nonneg_ae nn b.site_integrable,
      integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg z.1.2.1 z.2.2.1) hi]
    constructor
    · intro e
      filter_upwards [e,b.safe] with z hz hs
      have ha := Real.eq_one_of_pos_of_log_eq_zero (Background.limits z hs).1 (neg_eq_zero.mp hz)
      exact sub_eq_self.mp ha
    · intro e
      filter_upwards [e] with z hz
      change f z = 0 at hz
      change -Real.log (1 - f z) = 0
      simp [hz]
  change (∫ z, f z ∂b.μ) = _ at h
  rw [h, sq_eq_zero_iff, sub_eq_zero, eq_comm (a := (1:ℝ)), Real.exp_eq_one_iff,
    neg_eq_zero, intensity_zero] at he
  have hh : 0 ≤ b.mean := integral_nonneg_of_ae nn
  exact ⟨fun hp hw => hp.ne' (he.mpr hw), fun hw => lt_of_le_of_ne hh
    (fun e => hw (he.mp e.symm))⟩

end Unified.Quotient
