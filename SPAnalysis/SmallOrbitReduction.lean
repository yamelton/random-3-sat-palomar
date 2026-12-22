module
public import SPAnalysis.SmallSigns
import all SPAnalysis.SmallSigns
public import SPAnalysis.SmallInverse
import all SPAnalysis.SmallInverse
@[expose] public section


noncomputable section
open Set Filter SPA.Global
open scoped Topology
namespace SurveyPropagation

/-- The two orbit properties used by the all-k theorem. The metric,
density cover, variational argument, and both endpoint budgets have
already been instantiated on the printed carriers. -/
def SmallOrbitProperties (k : ℕ) (hk : k=3 ∨ k=4) : Prop :=
  ∀ (i : Fin (panelCount k)) (t : ℝ),t∈panelRegion k i →
    (∃ N,ordinary k (by omega) t.toNNReal N∈smallClass k i) ∧
    MapsTo (update k (by omega) t.toNNReal) (smallClass k i) (smallClass k i)

theorem all_k_of_small_orbits (orbit : ∀ k (hk : k=3 ∨ k=4), SmallOrbitProperties k hk) :
    WeakConvergenceAndUniqueZero := by
  classical
  intro k hk
  by_cases large : 5≤k
  · exact convergence_and_zero_ge_five k large
  have sm : k=3 ∨ k=4 := by omega
  have ep := orbit k sm
  have regional (i : Fin (panelCount k)) := small_region_of_orbits sm i
    (fun t ht => (ep i t ht).1) (fun t ht => (ep i t ht).2)
  let P (i : Fin (panelCount k)) := (regional i).choose
  have cov : (⋃ i,(P i).region)=domain k := by
    simpa only [P,(fun i => (regional i).choose_spec.1)] using panelRegion_cover k hk
  apply convergence_and_zero_at k hk ⟨_,P,cov⟩
  intro η sel
  let i := endpointPanel k sm
  have ends := bracket_on_panel sm
  have panel {t : ℝ} (ht : t∈panelRegion k i) : ∃ p : PanelData k hk t,p.carrier=smallClass k i := by
    obtain ⟨⟨N,en⟩,iv⟩ := ep i t ht
    exact ⟨smallPanel sm i ht N en iv,rfl⟩
  constructor
  · obtain ⟨p,cls⟩ := panel ends.1
    obtain ⟨x,hx,_,lim,_⟩ := selected_from_moment_contraction k hk (bracket k).1.toNNReal p.carrier p.compact
      p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
    have branch := sel _ (domain_of_region sm i ends.1)
    have member : η (bracket k).1∈smallClass k i := (tendsto_nhds_unique lim branch.1) ▸ (cls ▸ hx)
    exact small_left_of_invariance sm (ep i _ ends.1).2 member branch.2.1
  · obtain ⟨p,cls⟩ := panel ends.2
    rcases sm with rfl|rfl
    · exact three_right_of_endpoint_panel p (by simpa [i,endpointPanel,smallClass,groupCap] using cls) sel
    · exact four_right_of_endpoint_panel p (by simpa [i,endpointPanel,smallClass,groupCap] using cls) sel

end SurveyPropagation
