module
public import SPAnalysis.LeftTrialScores
import all SPAnalysis.LeftTrialScores
public import EndpointAudit.LeftCommonChecks
import all EndpointAudit.LeftCommonChecks
@[expose] public section


noncomputable section
open Set SurveyPropagation
open scoped NNReal

namespace SPA.MomentQuadrature

private abbrev commonRows : List Trial := [row5,row6,row7,row8,row9,row10]

attribute [local irreducible] leftTest
set_option maxRecDepth 8000

theorem exact_left (r : Trial) (hr : r∈trials) (hk : 2<r.k) :
    r.left.Contains ((bracket r.k).1.toNNReal:ℝ) := by
  obtain ⟨l,lr,u⟩ := bracket_in_domain r.k hk
  have dom : (bracket r.k).1∈domain r.k := ⟨l.le,(lr.trans u).le⟩
  rw [Real.coe_toNNReal _ (density_pos r.k hk _ dom).le]
  have eqn := congrArg Prod.fst (bracket_printed r hr)
  change (bracket r.k).1=(r.left10:ℝ)/10^10 at eqn
  rw [eqn]
  have v := I.contains_rat (r.left10:ℤ) (10^10) (by decide)
  norm_num only [Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Int.reducePow] at v ⊢
  convert! v using 2

set_option maxHeartbeats 900000 in
theorem selected_left_negative_ge_five {k : ℕ} (low : 5≤k) (η : ℝ → SurveyPropagation.Law)
    (sel : isSelection k (by omega) η) : selectedScore k (by omega) η (bracket k).1<0 := by
  by_cases big : 11≤k
  · exact (Common.large_signs big η sel).1
  have high : k≤10 := by omega
  have existsRow : ∃ r∈commonRows,r.k=k := by
    interval_cases k
    all_goals first | exact ⟨row5,by simp [commonRows],rfl⟩ | exact ⟨row6,by simp [commonRows],rfl⟩ |
      exact ⟨row7,by simp [commonRows],rfl⟩ | exact ⟨row8,by simp [commonRows],rfl⟩ |
      exact ⟨row9,by simp [commonRows],rfl⟩ | exact ⟨row10,by simp [commonRows],rfl⟩
  obtain ⟨r,mem,rfl⟩ := existsRow
  have hr : r∈trials := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
  have tests : ∀ z∈commonRows,leftTest z 64=true :=
    (List.all_eq_true (l:=commonRows) (p:=fun z => leftTest z 64)).mp five_through_ten_left_checks
  obtain ⟨l,lr,u⟩ := bracket_in_domain r.k (by omega)
  have dom : (bracket r.k).1∈domain r.k := ⟨l.le,(lr.trans u).le⟩
  exact negative_of_certificate r hr low high dom (exact_left r hr (by omega)) sel (tests r mem)

end SPA.MomentQuadrature
namespace SurveyPropagation

/-- The ordinary SP iteration on H_k, its unique zero, and the stated strict bracket,
including the six explicit finite brackets for k=5 through 10. -/
theorem convergence_and_zero_ge_five (k : ℕ) (hk : 5≤k) :
    ∃ (η : ℝ → Law) (a : ℝ), isSelection k (by omega) η ∧ a∈Ioo (bracket k).1 (bracket k).2 ∧
      selectedScore k (by omega) η a=0 ∧ ∀ t∈domain k,selectedScore k (by omega) η t=0 → t=a :=
  convergence_and_zero_at k (by omega) (families_ge_five hk) (fun η sel =>
    ⟨SPA.MomentQuadrature.selected_left_negative_ge_five hk η sel,selected_right_positive_ge_five hk η sel⟩)

theorem convergence_and_zero_of_three_four
    (three : ∃ (η : ℝ → Law) (a : ℝ), isSelection 3 (by decide) η ∧ a∈Ioo (bracket 3).1 (bracket 3).2 ∧
      selectedScore 3 (by decide) η a=0 ∧ ∀ t∈domain 3,selectedScore 3 (by decide) η t=0 → t=a)
    (four : ∃ (η : ℝ → Law) (a : ℝ), isSelection 4 (by decide) η ∧ a∈Ioo (bracket 4).1 (bracket 4).2 ∧
      selectedScore 4 (by decide) η a=0 ∧ ∀ t∈domain 4,selectedScore 4 (by decide) η t=0 → t=a) :
    WeakConvergenceAndUniqueZero := by
  intro k hk
  by_cases h : 5≤k
  · exact convergence_and_zero_ge_five k h
  · have hi : k≤4 := by omega
    interval_cases k <;> assumption

end SurveyPropagation
