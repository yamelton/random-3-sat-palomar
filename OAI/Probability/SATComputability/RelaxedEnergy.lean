module
/- Adapted from OpenAI's openai/math (Apache-2.0). Changes for Lean 4.24 and
   the selection of lemmas used here are documented in OAI/PORT.md. -/
public import OAI.Probability.SATComputability.VariableDeletion
import all OAI.Probability.SATComputability.VariableDeletion
@[expose] public section


namespace OAI

namespace FixedClauseThreshold.Computability

open Finset
open scoped BigOperators

noncomputable def relaxedMinimumViolations {n m : ℕ}
    (indices : Fin m → Fin 3 → Fin n) (signs : Fin m → Fin 3 → Bool) : ℕ :=
  Nat.find (show ∃ v : ℕ, ∃ s : Fin n → Bool,
      relaxedViolations s indices signs = v from
    ⟨relaxedViolations (fun _ => false) indices signs, (fun _ => false), rfl⟩)

theorem relaxedMinimum_attained {n m : ℕ}
    (indices : Fin m → Fin 3 → Fin n) (signs : Fin m → Fin 3 → Bool) :
    ∃ s, relaxedViolations s indices signs = relaxedMinimumViolations indices signs := by
  unfold relaxedMinimumViolations
  exact Nat.find_spec (p := fun v => ∃ s, relaxedViolations s indices signs = v) _

theorem relaxedMinimum_le {n m : ℕ}
    (indices : Fin m → Fin 3 → Fin n) (signs : Fin m → Fin 3 → Bool) (s : Fin n → Bool) :
    relaxedMinimumViolations indices signs ≤ relaxedViolations s indices signs :=
  Nat.find_min' _ ⟨s, rfl⟩

theorem relaxedMinimum_gt_of_deletion_unsat {n m r : ℕ}
    {indices : Fin m → Fin 3 → Fin n} {signs : Fin m → Fin 3 → Bool}
    (h : ¬deletionSatisfiable r indices signs) :
    r < relaxedMinimumViolations indices signs := by
  obtain ⟨s, hs⟩ := relaxedMinimum_attained indices signs
  rw [← hs]
  exact violations_gt_of_deletion_unsat h s

theorem relaxedMinimum_time_lower {n m r : ℕ} {a τ : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hτ : 0 ≤ τ)
    (indices : Fin m → Fin 3 → Fin n) (signs : Fin m → Fin 3 → Bool)
    (hsurvive : deletionSatisfiable r indices signs → a*n ≤ τ) :
    (r : ℝ) * (1 - τ/(a*n)) ≤ relaxedMinimumViolations indices signs := by
  have hden : 0 < a*(n : ℝ) := mul_pos ha (by exact_mod_cast hn)
  by_cases hs : deletionSatisfiable r indices signs
  · have htime : 1 ≤ τ/(a*n) := (le_div_iff₀ hden).mpr (by simpa using hsurvive hs)
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r)
      (show (1 : ℝ) - τ/(a*n) ≤ 0 by linarith)).trans
      (Nat.cast_nonneg _)
  · have hm : (r : ℝ) ≤ relaxedMinimumViolations indices signs := by
      exact_mod_cast (relaxedMinimum_gt_of_deletion_unsat hs).le
    have ht : 0 ≤ τ/(a*n) := div_nonneg hτ hden.le
    nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]

end FixedClauseThreshold.Computability

end OAI
