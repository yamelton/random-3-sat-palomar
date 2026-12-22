module
public import SPAnalysis.CompactCarriers
import all SPAnalysis.CompactCarriers
public import SPAnalysis.CommonInvariance
import all SPAnalysis.CommonInvariance
public import SPAnalysis.SevenInvariance
import all SPAnalysis.SevenInvariance
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal BigOperators

namespace SurveyPropagation.Common

theorem update_mem_of_seven {k : ℕ} (hk : 7 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) : inClass k (update k (by omega) t.toNNReal x) := by
  rcases eq_or_lt_of_le hk with rfl|h
  · exact seven_invariant ht hx
  · exact large_invariant h ht hx

theorem ordinary_mem {k : ℕ} (hk : 7 ≤ k) {t : ℝ} (ht : t ∈ domain k) (n : ℕ) :
    inClass k (ordinary k (by omega) t.toNNReal n) :=
  (show MapsTo (update k (by omega) t.toNNReal) {x : Law | inClass k x} {x : Law | inClass k x}
    from fun _ hx => update_mem_of_seven hk ht hx).iterate n (initial_mem k)

theorem selection_mem {k : ℕ} (hk : 7 ≤ k) {η : ℝ → Law} (sel : isSelection k (by omega) η)
    {t : ℝ} (ht : t ∈ domain k) : inClass k (η t) :=
  (closed_inClass k).mem_of_tendsto (sel t ht).1 (Eventually.of_forall (ordinary_mem hk ht))

set_option maxHeartbeats 1000000 in
/-- At any selected density the score of the ordinary initial law is a
lower bound. The passage to the limit uses the common inverse cap. -/
theorem initial_score_le_selected {k : ℕ} (hk : 7 ≤ k) {η : ℝ → Law}
    (sel : isSelection k (by omega) η) {t : ℝ} (ht : t ∈ domain k) :
    score k (by omega) t.toNNReal initial ≤ selectedScore k (by omega) η t := by
  let x := ordinary k (by omega) t.toNNReal
  let T := update k (by omega) t.toNNReal
  let F := score k (by omega) t.toNNReal
  have pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr (density_pos k (by omega) t ht)
  have ord (n : ℕ) : inClass k (x n) := ordinary_mem hk ht n
  have next (n : ℕ) : x (n+1) = T (x n) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone (fun n => F (x n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [next]
    by_cases eqn : T (x n) = x n
    · rw [eqn]
    · exact (score_strict_ascent k (by omega) _ pos _ (ord n).2.2.1 eqn).le
  have hx := selection_mem hk sel ht
  let S := {z : Law | finiteInverse z ∧ inverseMoment z ≤ 11/4}
  have lim : Tendsto x atTop (𝓝[S] (η t)) := tendsto_nhdsWithin_iff.mpr
    ⟨(sel t ht).1, Eventually.of_forall (fun n => (ord n).2.2)⟩
  have scorelim : Tendsto (fun n => F (x n)) atTop (𝓝 (F (η t))) :=
    ((score_continuous_on_cap k (by omega) t.toNNReal (11/4)) (η t) hx.2.2).tendsto.comp lim
  have le : F (x 0) ≤ F (η t) := le_of_tendsto_of_tendsto' tendsto_const_nhds scorelim
    (fun n => mono (Nat.zero_le n))
  exact le

end SurveyPropagation.Common

