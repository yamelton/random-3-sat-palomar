module
public import SPAnalysis.FivePanel
import all SPAnalysis.FivePanel
public import SPAnalysis.FiveChecked
import all SPAnalysis.FiveChecked
public import SPAnalysis.RemainingCases
import all SPAnalysis.RemainingCases
@[expose] public section


noncomputable section
open Set
namespace SurveyPropagation

theorem families_ge_five {k : ℕ} (hk : 5≤k) :
    ∃ (n : ℕ) (P : Fin n → RegionalPanel k (by omega)), (⋃ i,(P i).region)=domain k := by
  obtain ⟨data⟩ := SPA.Global.verified_five_tests
  exact families_from_five_traces data hk

/-- Convergence from the prescribed half-message law throughout H_k, including k=5. -/
theorem convergence_ge_five (k : ℕ) (hk : 5≤k) :
    ∃ η : ℝ → Law,isSelection k (by omega) η := selection_of_cover (families_ge_five hk)

theorem selected_score_strictMono_ge_five {k : ℕ} (hk : 5≤k) (η : ℝ → Law)
    (sel : isSelection k (by omega) η) : StrictMonoOn (selectedScore k (by omega) η) (domain k) := by
  obtain ⟨n,P,cov⟩ := families_ge_five hk
  have der := derivative_on_density_cover k (by omega) P cov η sel
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (der t ht).continuousWithinAt)
  intro t ht; rw [interior_Icc] at ht
  have mem : t∈domain k := ⟨ht.1.le,ht.2.le⟩
  rw [((der t mem).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
  have ser := clause_series k (by omega) (η t) (sel t mem).2.2.1
  change 0 < ∫ p, logCost p ∂(productLaw k (by omega) (η t) : MeasureTheory.Measure Message)
  rw [←ser.tsum_eq]
  exact (pow_pos (sel t mem).2.2.2 k).trans_le (mean_pow_le_slope k (η t) ser.summable)

theorem convergence_and_zero_of_remaining_three_four
    (families : ∀ k (hk : 2<k), k≤4 → ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk), (⋃ i,(P i).region)=domain k)
    (signs : ∀ k (hk : 2<k), k≤10 → ∀ η : ℝ → Law,isSelection k hk η →
      selectedScore k hk η (bracket k).1<0 ∧ 0<selectedScore k hk η (bracket k).2) :
    WeakConvergenceAndUniqueZero := by
  apply convergence_and_zero_of_remaining_cases _ signs
  intro k hk _; by_cases small : k≤4
  · exact families k hk small
  · exact families_ge_five (by omega)

end SurveyPropagation
