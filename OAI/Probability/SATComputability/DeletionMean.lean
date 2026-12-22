module
/- Adapted from OpenAI's openai/math (Apache-2.0). Changes for Lean 4.24 and
   the selection of lemmas used here are documented in OAI/PORT.md. -/
public import OAI.Probability.SATComputability.DeletionIncrement
import all OAI.Probability.SATComputability.DeletionIncrement
@[expose] public section


namespace OAI

namespace FixedClauseThreshold.Computability

open DilutedSpinGlass MeasureTheory
open scoped BigOperators

theorem sum_inverse_five_sixths (r : ℕ) :
    (∑ j ∈ Finset.range r, ((j : ℝ)+1)^(-(5/6 : ℝ))) ≤
      6 * (r : ℝ)^(1/6 : ℝ) := by
  -- Discrete concavity of x^(1/6) gives the bound including the first term.
  induction r with
  | zero => norm_num [Real.zero_rpow]
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (0 : ℝ) < r+1 := by positivity
    have hh : (-1 : ℝ) ≤ -1/(r+1 : ℝ) := (le_div_iff₀ h).mpr (by linarith)
    have hc := rpow_one_add_le_one_add_mul_self hh
      (by norm_num : (0 : ℝ) ≤ 1/6) (by norm_num)
    rw [show (1 : ℝ) + -1/((r : ℝ)+1) = r/((r : ℝ)+1) by field_simp; ring,
      Real.div_rpow (by positivity) h.le] at hc
    have h' := (div_le_iff₀ (by positivity : 0 < (r+1 : ℝ)^(1/6 : ℝ))).mp hc
    rw [show -(5/6 : ℝ) = 1/6-1 by norm_num, Real.rpow_sub_one h.ne']
    have he : (-1 / ((r : ℝ) + 1)) * ((r : ℝ)+1)^(1/6 : ℝ) =
        -(((r : ℝ)+1)^(1/6 : ℝ) / (r+1 : ℝ)) := by ring
    linarith only [ih, h', he]

theorem finite_deletion_mean {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    {n r : ℕ} (t : Ω → Finset (Fin n) → ℝ) (ht : ∀ ω, Monotone (t ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hmoment : ∀ j < r, ∀ v : Fin n, P.expect (fun ω =>
      (freeDeletionTime (t ω) j v - bestDeletionTime (t ω) j)^(6/5 : ℝ)) ≤ C) :
    P.expect (fun ω => bestDeletionTime (t ω) r) -
        P.expect (fun ω => bestDeletionTime (t ω) 0) ≤
      6 * ((n : ℝ)*C)^(5/6 : ℝ) * (r : ℝ)^(1/6 : ℝ) := by
  let A := fun j => P.expect (fun ω => bestDeletionTime (t ω) j)
  have hnc : 0 ≤ (n : ℝ)*C := mul_nonneg (Nat.cast_nonneg _) hC
  have hj (j : ℕ) (hj : j < r) :
      A (j+1) - A j ≤ ((n : ℝ)*C)^(5/6 : ℝ) *
        ((j : ℝ)+1)^(-(5/6 : ℝ)) := by
    have h := mean_deletion_increment P t ht (Nat.succ_pos j)
      (by norm_num : (1 : ℝ) ≤ 6/5) (by
        simpa only [Nat.succ_sub_one] using hmoment j hj)
    simp only [Nat.succ_sub_one, Nat.cast_succ, one_div, FiniteLaw.expect_sub] at h
    norm_num only [inv_div, div_one] at h
    apply h.trans_eq
    rw [Real.div_rpow hnc (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity)]
  change A r - A 0 ≤ _
  calc
    _ = ∑ j ∈ Finset.range r, (A (j+1)-A j) := (Finset.sum_range_sub A r).symm
    _ ≤ ∑ j ∈ Finset.range r, ((n : ℝ)*C)^(5/6 : ℝ) *
        ((j : ℝ)+1)^(-(5/6 : ℝ)) :=
      Finset.sum_le_sum (fun j hj' => hj j (Finset.mem_range.mp hj'))
    _ = ((n : ℝ)*C)^(5/6 : ℝ) *
        ∑ j ∈ Finset.range r, ((j : ℝ)+1)^(-(5/6 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ((n : ℝ)*C)^(5/6 : ℝ) * (6*(r : ℝ)^(1/6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inverse_five_sixths r) (Real.rpow_nonneg hnc _)
    _ = _ := by ring

end FixedClauseThreshold.Computability

end OAI
