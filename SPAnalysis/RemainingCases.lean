module
public import SPAnalysis.SixCover
import all SPAnalysis.SixCover
@[expose] public section


noncomputable section
open Set

namespace SurveyPropagation

/-- The outstanding cases of the global assembly theorem. The ordinary
iteration, the score, the density intervals and their brackets are the
ones used by the unconditional large-k results. -/
theorem convergence_and_zero_of_remaining_cases
    (smallFamilies : ∀ k (hk : 2 < k), k ≤ 5 →
      ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk), (⋃ i, (P i).region) = domain k)
    (smallSigns : ∀ k (hk : 2 < k), k ≤ 10 → ∀ η : ℝ → Law, isSelection k hk η →
      selectedScore k hk η (bracket k).1 < 0 ∧ 0 < selectedScore k hk η (bracket k).2) :
    WeakConvergenceAndUniqueZero := by
  apply convergence_and_zero_of_variational_cover
  · intro k hk
    by_cases h : k ≤ 5
    · exact smallFamilies k hk h
    · exact families_ge_six (by omega)
  · intro k hk η sel
    by_cases h : k ≤ 10
    · exact smallSigns k hk h η sel
    · exact Common.large_signs (by omega) η sel

end SurveyPropagation
