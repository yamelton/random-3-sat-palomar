module
public import SurveyLink.Score
import all SurveyLink.Score
public import ThreeSat.Lower
import all ThreeSat.Lower
public import SPAnalysis.ThreeSharper
import all SPAnalysis.ThreeSharper
@[expose] public section


/-! The selected zero and the proper-clause threshold belong to the same statement.
The upper bound is unconditional. The lower bound still requires a planting. -/

open SurveyPropagation OAI.FixedClauseThreshold Set Filter
open scoped NNReal
noncomputable section

namespace ThreeSat.Link

/-- The selected zero is defined through the ordinary iterates and the real
score, independently of any numerical interval and any SAT probability. -/
def SelectedZero (r : ℝ) : Prop :=
  r ∈ domain 3 ∧ ∃ η : ℝ → Law,
    isSelection 3 (by decide) η ∧ selectedScore 3 (by decide) η r = 0

def lowerEndpoint : ℝ := 42667842934 / 10^10

theorem interval_inside : Icc lowerEndpoint threeSharperDensity ⊆ domain 3 := by
  apply Icc_subset_Icc <;> norm_num [lowerEndpoint, threeSharperDensity, leftDensity, rightDensity]

theorem selected_unique :
    ∃! r : ℝ, SelectedZero r := by
  obtain ⟨η, a, sel, ha, zero, unique⟩ := three_sharper_bracket
  refine ⟨a, ⟨interval_inside ⟨ha.1.le, ha.2.le⟩, η, sel, zero⟩, ?_⟩
  rintro t ⟨ht, η', sel', hz⟩
  have he := tendsto_nhds_unique (sel t ht).1 (sel' t ht).1
  apply unique t ht
  unfold selectedScore at *
  rwa [he]

def rSP := Classical.choose selected_unique.exists

theorem selected : SelectedZero rSP := Classical.choose_spec selected_unique.exists

theorem selected_iff (r : ℝ) : SelectedZero r ↔ r = rSP :=
  ⟨fun h => selected_unique.unique h selected, fun h => h.symm ▸ selected⟩

theorem bracket_rSP : lowerEndpoint < rSP ∧ rSP < threeSharperDensity := by
  obtain ⟨η, a, sel, ha, zero, _⟩ := three_sharper_bracket
  have he := (selected_iff a).mp ⟨interval_inside ⟨ha.1.le, ha.2.le⟩, η, sel, zero⟩
  rw [← he]
  exact ha

theorem positive : 0 < rSP :=
  lt_trans (by norm_num [lowerEndpoint] : (0 : ℝ) < lowerEndpoint) bracket_rSP.1

theorem positive_to_right (η : ℝ → Law) (sel : isSelection 3 (by decide) η)
    {t : ℝ} (ht : rSP < t) (ht' : t ≤ threeSharperDensity) :
    0 < selectedScore 3 (by decide) η t := by
  obtain ⟨n, P, cover⟩ := families 3 (by decide)
  have hc : ContinuousOn (selectedScore 3 (by decide) η) (domain 3) :=
    fun s hs => (derivative_on_density_cover 3 (by decide) P cover η sel s hs).continuousWithinAt
  have hsub : Icc t threeSharperDensity ⊆ domain 3 :=
    fun _ hu => interval_inside ⟨((bracket_rSP.1.trans ht).le.trans hu.1), hu.2⟩
  by_contra! h
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc ht' (hc.mono hsub)
    (show (0 : ℝ) ∈ _ from ⟨h, (three_sharper_selected_positive η sel).le⟩)
  have he := (selected_iff s).mp ⟨hsub hs, η, sel, hz⟩
  exact ht.not_ge (he ▸ hs.1)

/-- The upper bound follows from the moment interpolation and the published
selection theorem. No random SAT upper bound is imported. -/
theorem threshold_le_SP : limitingCenter 3 ≤ rSP := by
  by_contra! hlt
  obtain ⟨t, ht, hhi⟩ := exists_between (lt_min hlt bracket_rSP.2)
  have htc := hhi.trans_le (min_le_left _ _)
  have htb := hhi.trans_le (min_le_right _ _)
  obtain ⟨η, sel, _⟩ := selected.2
  have hdom := interval_inside (a := t) ⟨(bracket_rSP.1.trans ht).le, htb.le⟩
  have hpos := positive_to_right η sel ht htb.le
  have h := upper_of_positive_score (r := t.toNNReal) (η t) (sel _ hdom).2.2.1 hpos
  rw [Real.coe_toNNReal _ (positive.trans ht).le] at h
  exact htc.not_ge h

theorem unsatisfiable_above : UnsatisfiableAbove rSP :=
  fun c hc => supercritical_limit 3 (by decide) c (threshold_le_SP.trans_lt hc)

theorem numerical_upper : limitingCenter 3 < 426678429403 / 10^11 :=
  threshold_le_SP.trans_lt bracket_rSP.2

/-- Explicit remaining hypothesis at the unique selected zero. -/
theorem threshold_of_planting (hp : CheapPlanting rSP) :
    limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  ⟨le_antisymm threshold_le_SP hp.lower, positive, hp.below, unsatisfiable_above⟩

theorem threshold_of_warnings (hw : WarningCriterion rSP) :
    limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  threshold_of_planting hw.cheap

end ThreeSat.Link
