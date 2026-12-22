module
/- Adapted from OpenAI's openai/math (Apache-2.0). Changes for Lean 4.24 and
   the selection of lemmas used here are documented in OAI/PORT.md. -/
public import OAI.Probability.SATComputability.RelaxedEnergy
import all OAI.Probability.SATComputability.RelaxedEnergy
public import OAI.Probability.DilutedSpin.FiniteLaw
import all OAI.Probability.DilutedSpin.FiniteLaw
@[expose] public section


namespace OAI

namespace FixedClauseThreshold.Computability

open DilutedSpinGlass MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

abbrev RelaxedClause (n : ℕ) := (Fin 3 → Fin n) × (Fin 3 → Bool)

noncomputable def clauseMinimum {n m : ℕ} (cs : Fin m → RelaxedClause n) : ℕ :=
  relaxedMinimumViolations (fun j => (cs j).1) (fun j => (cs j).2)

theorem relaxedViolations_eq_sum {n m : ℕ} (s : Fin n → Bool)
    (indices : Fin m → Fin 3 → Fin n) (signs : Fin m → Fin 3 → Bool) :
    relaxedViolations s indices signs =
      ∑ j, if relaxedClauseSatisfied s (indices j) (signs j) then 0 else 1 := by
  simp only [relaxedViolations, Finset.card_eq_sum_ones, Finset.sum_filter, ite_not]

theorem clauseMinimum_le_length {n m : ℕ} (cs : Fin m → RelaxedClause n) :
    clauseMinimum cs ≤ m := by
  exact (relaxedMinimum_le _ _ (fun _ => false)).trans
    ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))

theorem clauseMinimum_le_add_one {n m : ℕ} (cs ds : Fin m → RelaxedClause n)
    (q : Fin m) (h : ∀ j, j ≠ q → cs j = ds j) :
    clauseMinimum cs ≤ clauseMinimum ds + 1 := by
  classical
  obtain ⟨s, hs⟩ := relaxedMinimum_attained (fun j => (ds j).1) (fun j => (ds j).2)
  apply (relaxedMinimum_le _ _ s).trans
  unfold clauseMinimum
  rw [← hs]
  let S := Finset.univ.filter fun j => ¬relaxedClauseSatisfied s (ds j).1 (ds j).2
  have hsub : (Finset.univ.filter fun j =>
      ¬relaxedClauseSatisfied s (cs j).1 (cs j).2) ⊆ insert q S := by
    intro j hj
    by_cases hjq : j = q
    · exact Finset.mem_insert.mpr (Or.inl hjq)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← h j hjq]
      exact (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem clauseMinimum_update_bound {n m : ℕ} (cs : Fin m → RelaxedClause n)
    (q : Fin m) (c : RelaxedClause n) :
    |(clauseMinimum cs : ℝ) - clauseMinimum (Function.update cs q c)| ≤ 1 := by
  have h : ∀ j, j ≠ q → cs j = Function.update cs q c j := by
    intro j hj
    exact (Function.update_of_ne hj c cs).symm
  have h₁ := clauseMinimum_le_add_one cs (Function.update cs q c) q h
  have h₂ := clauseMinimum_le_add_one (Function.update cs q c) cs q
    (fun j hj => (h j hj).symm)
  have h₁' : (clauseMinimum cs : ℝ) ≤ clauseMinimum (Function.update cs q c) + 1 := by
    exact_mod_cast h₁
  have h₂' : (clauseMinimum (Function.update cs q c) : ℝ) ≤ clauseMinimum cs + 1 := by
    exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clauseMinimum_cons_bounds {n m : ℕ} (cs : Fin m → RelaxedClause n)
    (c : RelaxedClause n) :
    clauseMinimum cs ≤ clauseMinimum (Fin.cons c cs) ∧
      clauseMinimum (Fin.cons c cs) ≤ clauseMinimum cs + 1 := by
  have he (s : Fin n → Bool) :
      relaxedViolations s (fun j => ((Fin.cons c cs : Fin (m+1) → RelaxedClause n) j).1)
        (fun j => ((Fin.cons c cs : Fin (m+1) → RelaxedClause n) j).2) =
        (if relaxedClauseSatisfied s c.1 c.2 then 0 else 1) +
          relaxedViolations s (fun j => (cs j).1) (fun j => (cs j).2) := by
    simp only [relaxedViolations_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · obtain ⟨s, hs⟩ := relaxedMinimum_attained
      (fun j => ((Fin.cons c cs : Fin (m+1) → RelaxedClause n) j).1)
      (fun j => ((Fin.cons c cs : Fin (m+1) → RelaxedClause n) j).2)
    apply (relaxedMinimum_le _ _ s).trans
    change _ ≤ relaxedMinimumViolations _ _
    rw [← hs, he]
    omega
  · obtain ⟨s, hs⟩ := relaxedMinimum_attained (fun j => (cs j).1) (fun j => (cs j).2)
    apply (relaxedMinimum_le _ _ s).trans
    change _ ≤ relaxedMinimumViolations _ _ + 1
    rw [he, ← hs]
    split <;> omega

end FixedClauseThreshold.Computability

end OAI
