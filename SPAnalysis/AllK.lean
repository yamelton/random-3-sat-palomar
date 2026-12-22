module
public import SPAnalysis.OrbitOutput
import all SPAnalysis.OrbitOutput
@[expose] public section


noncomputable section
open Set Filter SPA.Global
open scoped Topology
namespace SurveyPropagation

/-- For k=3 and k=4 the ordinary iteration enters each density panel's
carrier, and one further update preserves it for every law in the carrier. -/
theorem small_orbits (k : ℕ) (hk : k=3 ∨ k=4) : SmallOrbitProperties k hk :=
  small_orbits_of_image Reference.real_orbit_image k hk

/-- A finite cover of H_k by panels for the actual SP update. -/
theorem families : ∀ k (hk : 2<k), ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk),
    (⋃ i,(P i).region)=domain k := by
  classical
  intro k hk
  by_cases large : 5≤k
  · exact families_ge_five large
  have sm : k=3 ∨ k=4 := by omega
  have ep := small_orbits k sm
  have regional (i : Fin (panelCount k)) := small_region_of_orbits sm i
    (fun t ht => (ep i t ht).1) (fun t ht => (ep i t ht).2)
  let P (i : Fin (panelCount k)) := (regional i).choose
  exact ⟨_,P,by simpa only [P,(fun i => (regional i).choose_spec.1)] using panelRegion_cover k hk⟩

/-- Strict signs at the two printed endpoints for every selected limit. -/
theorem signs : ∀ k (hk : 2<k) (η : ℝ → Law), isSelection k hk η →
    selectedScore k hk η (bracket k).1<0 ∧ 0<selectedScore k hk η (bracket k).2 := by
  intro k hk η sel
  by_cases large : 5≤k
  · exact ⟨SPA.MomentQuadrature.selected_left_negative_ge_five large η sel,selected_right_positive_ge_five large η sel⟩
  have sm : k=3 ∨ k=4 := by omega
  have ep := small_orbits k sm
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

/-- Convergence from the ordinary initialization and existence and uniqueness
of the zero on H_k, strictly between the stated endpoints, for every k≥3. -/
theorem allK : WeakConvergenceAndUniqueZero :=
  convergence_and_zero_of_variational_cover families signs

end SurveyPropagation
