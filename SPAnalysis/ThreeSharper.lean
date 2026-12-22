module
public import SPAnalysis.AllK
import all SPAnalysis.AllK
public import EndpointAudit.ThreeSharperCheck
import all EndpointAudit.ThreeSharperCheck
@[expose] public section


noncomputable section
open Set Filter
open scoped Topology

namespace SurveyPropagation

abbrev threeSharperDensity : ℝ := 426678429403 / 10^11

/-- Positivity of the real SP functional at the ten-atom trial law. -/
theorem three_sharper_trial_positive :
    0 < score 3 (by decide) threeSharperDensity.toNNReal
      (SPA.SiteQuadrature.printedLaw SPA.row3 (by simp [SPA.trials])) := by
  apply SPA.SiteQuadrature.positive_of_certificate SPA.row3
    (by simp [SPA.trials]) (by decide) _ _ SPA.SiteQuadrature.three_sharper_check
  rw [Real.coe_toNNReal _ (by norm_num [threeSharperDensity])]
  have h := SPA.I.contains_rat 426678429403 (10^11) (by decide)
  convert! h using 1
  norm_num [SPA.ThreeScore.strongerDensity, threeSharperDensity]

/-- At the sharper density, panel 34 contains the selected limit of the
ordinary iteration and the ten-atom trial law. -/
theorem three_sharper_selected_positive (η : ℝ → Law) (sel : isSelection 3 (by decide) η) :
    0 < selectedScore 3 (by decide) η threeSharperDensity := by
  let i := endpointPanel 3 (Or.inl rfl)
  have ht : threeSharperDensity ∈ domain 3 := by
    norm_num [threeSharperDensity, domain, leftDensity, rightDensity, mem_Icc]
  have panel : threeSharperDensity ∈ panelRegion 3 i := by
    change _ ∧ threeSharperDensity ∈ Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500))
    exact ⟨ht, by norm_num [threeSharperDensity, mem_Icc]⟩
  obtain ⟨⟨N, entry⟩, inv⟩ := small_orbits 3 (Or.inl rfl) i _ panel
  let p := smallPanel (Or.inl rfl) i panel N entry inv
  have carrier : p.carrier = TrialLaw.smallCarrier 3 33 (14/3) := by
    change smallClass 3 i = _
    norm_num [smallClass, i, endpointPanel, SPA.Global.groupCap]
  obtain ⟨y, hy, _, lim, unique⟩ := selected_from_moment_contraction 3 (by decide)
    threeSharperDensity.toNNReal p.carrier p.compact p.N p.entry p.invariant
    p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have eqn := tendsto_nhds_unique lim (sel _ ht).1
  have cap (x : Law) (hx : x ∈ p.carrier) : finiteInverse x ∧ inverseMoment x ≤ 14/3 :=
    TrialLaw.smallCarrier_cap (k := 3) (i := 33) (carrier ▸ hx)
  apply three_sharper_trial_positive.trans_le
  apply selected_maximizes_of_ascent 3 (by decide) threeSharperDensity.toNNReal
    p.carrier p.compact (η _) (eqn ▸ hy) p.invariant (eqn ▸ unique)
    ((score_continuous_on_cap 3 (by decide) _ (14/3)).mono cap)
  · exact fun x hx => score_strict_ascent 3 (by decide) _ (by norm_num [threeSharperDensity])
      x (cap x hx).1
  · rw [carrier]
    exact TrialLaw.printed_three_mem.mem_carrier

/-- The ordinary three-SAT SP iteration selects a law on the entire stated
density interval. Its unique zero lies strictly between the exact decimals
4.2667842934 and 4.26678429403. -/
theorem three_sharper_bracket :
    ∃ (η : ℝ → Law) (a : ℝ), isSelection 3 (by decide) η ∧
      a ∈ Ioo (42667842934 / 10^10 : ℝ) (426678429403 / 10^11 : ℝ) ∧
      selectedScore 3 (by decide) η a = 0 ∧
      ∀ t ∈ domain 3, selectedScore 3 (by decide) η t = 0 → t = a := by
  obtain ⟨η, a, sel, _, zero, unique⟩ := allK 3 (by decide)
  obtain ⟨n, P, cover⟩ := families 3 (by decide)
  have cont : ContinuousOn (selectedScore 3 (by decide) η) (domain 3) :=
    fun t ht => (derivative_on_density_cover 3 (by decide) P cover η sel t ht).continuousWithinAt
  let l : ℝ := 42667842934 / 10^10
  have left : selectedScore 3 (by decide) η l < 0 := (signs 3 (by decide) η sel).1
  have sub : Icc l threeSharperDensity ⊆ domain 3 := by
    apply Icc_subset_Icc <;> norm_num [l, threeSharperDensity, leftDensity, rightDensity]
  obtain ⟨v, hv, root⟩ := intermediate_value_Ioo
    (show l ≤ threeSharperDensity by norm_num [l, threeSharperDensity]) (cont.mono sub)
    (show (0 : ℝ) ∈ _ from ⟨left, three_sharper_selected_positive η sel⟩)
  have eqn := unique v (sub ⟨hv.1.le, hv.2.le⟩) root
  exact ⟨η, a, sel, eqn ▸ hv, zero, unique⟩

end SurveyPropagation
