module
public import Stationarity.Path
import all Stationarity.Path
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
@[expose] public section


/-!
Arbitrary arity, with d = k - 1. The assumptions on a comparison are the
first insertion series and the change in the clause penalty. They carry
their convergence. The site curvature will be obtained from the positive
exponential integral in the spectral argument. No finite truncation.
-/
open Set MeasureTheory
noncomputable section
namespace Stationarity

def gap (d : ℕ) (s t : ℝ) :=
  s^(d+1) - (d+1:ℝ)*s*t^d + d*t^(d+1)

@[simp] theorem gap_self (d : ℕ) (s : ℝ) : gap d s s = 0 := by
  unfold gap
  rw [pow_succ]
  ring

theorem gap_succ (d : ℕ) (s t : ℝ) :
    gap (d+1) s t = s * gap d s t + (d+1:ℝ)*t^d*(s-t)^2 := by
  unfold gap
  push_cast
  simp only [pow_succ]
  ring

theorem gap_nonneg (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ gap d s t := by
  induction d with
  | zero => simp [gap]
  | succ d ih =>
    rw [gap_succ]
    exact add_nonneg (mul_nonneg hs ih) (by positivity)

theorem gap_pos {d : ℕ} (hd : 1 ≤ d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hne : s ≠ t) : 0 < gap d s t := by
  rcases d with _|d
  · exact False.elim (Nat.not_succ_le_zero _ hd)
  rcases ht.eq_or_lt with he|ht'
  · subst t
    have hp := hs.lt_of_ne (Ne.symm hne)
    simpa [gap] using pow_pos hp ((d+1)+1)
  rw [gap_succ]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs (gap_nonneg d hs ht))
    (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

theorem gap_two (s t : ℝ) : gap 2 s t = (s-t)^2*(s+2*t) := by
  unfold gap
  norm_num
  ring

variable {ι : Type*} {d : ℕ} {r : ℝ} {w a c s : ι → ℝ} {Δ : ℝ}

/-- a and c are moments before and after the comparison. s is the
updated law at a. Δ is the score change. No extremality assumption. -/
structure Comparison (d : ℕ) (r : ℝ) (w a c s : ι → ℝ) (Δ : ℝ) where
  site : Curve
  initial : HasSum (fun i => r*(d+1:ℝ)*(w i*s i*(c i^d-a i^d))) (site.slope 0)
  clause : HasSum (fun i => r*d*(w i*(c i^(d+1)-a i^(d+1))))
    (site.value 1 - site.value 0 - Δ)

namespace Comparison

/-- The common identity with two arbitrary calibrated laws. -/
theorem identity (P : Comparison d r w a c s Δ) :
    HasSum (fun i => r*w i*(gap d (s i) (a i) - gap d (s i) (c i)))
      (Δ - P.site.remainder) := by
  rw [P.site.taylor, show Δ - (P.site.value 1 - P.site.value 0 - P.site.slope 0) =
    P.site.slope 0 - (P.site.value 1 - P.site.value 0 - Δ) by ring]
  apply (P.initial.sub P.clause).congr_fun
  intro i
  unfold gap
  ring

theorem anchored (P : Comparison d r w a c a Δ) :
    HasSum (fun i => r*w i*gap d (a i) (c i)) (P.site.remainder - Δ) := by
  rw [← neg_sub Δ]
  exact P.identity.neg.congr_fun (fun i => by simp)

theorem updated (P : Comparison d r w a c c Δ) :
    HasSum (fun i => r*w i*gap d (c i) (a i)) (Δ - P.site.remainder) :=
  P.identity.congr_fun (fun i => by simp)

theorem improves (P : Comparison d r w a c c Δ)
    (hr : 0 < r) (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ P.site.V t) :
    0 ≤ Δ := by
  have h := P.updated.nonneg (fun i => mul_nonneg (mul_pos hr (hw i)).le
    (gap_nonneg d (hc i) (ha i)))
  exact (P.site.remainder_nonneg hV).trans (sub_nonneg.mp h)

theorem strictly_improves (P : Comparison d r w a c c Δ)
    (hd : 1 ≤ d) (hr : 0 < r) (hw : ∀ i, 0 < w i)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ P.site.V t)
    (hne : c ≠ a) : 0 < Δ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h := P.updated.summable.tsum_pos (fun j => mul_nonneg (mul_pos hr (hw j)).le
    (gap_nonneg d (hc j) (ha j))) i
      (mul_pos (mul_pos hr (hw i)) (gap_pos hd (hc i) (ha i) hi))
  rw [P.updated.tsum_eq] at h
  exact lt_of_le_of_lt (P.site.remainder_nonneg hV) (sub_pos.mp h)

end Comparison
end Stationarity

