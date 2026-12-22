module
public import SPAnalysis.ThreeLeft
import all SPAnalysis.ThreeLeft
public import SPAnalysis.FourLeft
import all SPAnalysis.FourLeft
public import SPAnalysis.SmallRegions
import all SPAnalysis.SmallRegions
@[expose] public section


noncomputable section
open Set Filter SPA.Global
open scoped Topology
namespace SurveyPropagation

def endpointPanel (k : ℕ) (hk : k=3 ∨ k=4) : Fin (panelCount k) :=
  ⟨if k=3 then 33 else 6,by rcases hk with rfl|rfl <;> decide⟩

theorem bracket_on_panel {k : ℕ} (hk : k=3 ∨ k=4) :
    (bracket k).1∈panelRegion k (endpointPanel k hk) ∧ (bracket k).2∈panelRegion k (endpointPanel k hk) := by
  obtain ⟨l,lr,r⟩ := bracket_in_domain k (by omega)
  have lo : (bracket k).1∈domain k := ⟨l.le,(lr.trans r).le⟩
  have hi : (bracket k).2∈domain k := ⟨(l.trans lr).le,r.le⟩
  rcases hk with rfl|rfl
  · change (_ ∧ _∈Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500))) ∧
        (_ ∧ _∈Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500)))
    exact ⟨⟨lo,by change (42667842934/10^10:ℝ)∈_; norm_num [mem_Icc]⟩,
           ⟨hi,by change (42667842941/10^10:ℝ)∈_; norm_num [mem_Icc]⟩⟩
  · change (_ ∧ _∈Icc (909/100+6*(2001/16000)) (909/100+(6+1)*(2001/16000))) ∧
        (_ ∧ _∈Icc (909/100+6*(2001/16000)) (909/100+(6+1)*(2001/16000)))
    have eqn : bracket 4=printed SPA.row4 := rfl
    exact ⟨⟨lo,by rw [eqn]; norm_num [printed,SPA.row4,mem_Icc]⟩,
           ⟨hi,by rw [eqn]; norm_num [printed,SPA.row4,mem_Icc]⟩⟩

/-- Every fixed law in the printed invariant endpoint panel has strictly
negative score at the left endpoint. -/
theorem small_left_of_invariance {k : ℕ} (hk : k=3 ∨ k=4)
    (inv : MapsTo (update k (by omega) (bracket k).1.toNNReal)
      (smallClass k (endpointPanel k hk)) (smallClass k (endpointPanel k hk)))
    {z : Law} (hz : z∈smallClass k (endpointPanel k hk))
    (fixed : update k (by omega) (bracket k).1.toNNReal z=z) :
    score k (by omega) (bracket k).1.toNNReal z<0 := by
  rcases hk with rfl|rfl
  · have q := panel_residual_budget (Or.inl rfl : 3=3 ∨ 3=4) SPA.ThreeLeft.threePanel (bracket_on_panel (Or.inl rfl)).1
      inv hz fixed SPA.ThreeLeft.three_trial_member
    let α := (bracket 3).1.toNNReal
    let x := SPA.ThreeLeft.trial
    let e := squaredDistance (panelWeight 3 33) (update 3 (by decide) α x) x
    change score 3 (by decide) α z-score 3 (by decide) α x≤((3:ℕ):ℝ)*((3-1:ℕ):ℝ)/2*(α:ℝ)/(1-98/100)*e at q
    have neg := SPA.ThreeLeft.three_left_budget_negative
    change score 3 (by decide) α x+3*(α:ℝ)/(1-98/100)*e<0 at neg
    change score 3 (by decide) α z<0; norm_num at q neg; linarith only [q,neg]
  · have q := panel_residual_budget (Or.inr rfl : 4=3 ∨ 4=4) SPA.MomentQuadrature.fourPanel (bracket_on_panel (Or.inr rfl)).1
      inv hz fixed SPA.MomentQuadrature.four_trial_member
    let α := (bracket 4).1.toNNReal
    let x := SPA.SiteQuadrature.printedLaw SPA.row4 (by simp [SPA.trials])
    let e := squaredDistance (panelWeight 4 6) (update 4 (by decide) α x) x
    change score 4 (by decide) α z-score 4 (by decide) α x≤((4:ℕ):ℝ)*((4-1:ℕ):ℝ)/2*(α:ℝ)/(1-99/100)*e at q
    have neg := SPA.MomentQuadrature.four_left_budget_negative
    change score 4 (by decide) α x+6*(α:ℝ)/(1-99/100)*e<0 at neg
    change score 4 (by decide) α z<0; norm_num at q neg; linarith only [q,neg]

end SurveyPropagation
