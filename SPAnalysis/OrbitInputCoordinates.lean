module
public import SPAnalysis.OrbitInputMass
import all SPAnalysis.OrbitInputMass
@[expose] public section


noncomputable section
namespace SPA.Global
open ThreeBox SurveyPropagation Grid Set

theorem input_coordinate {b : Box} {d : Domain} {v : InputBox} (tr : InputTrace b d v)
    {x : SurveyPropagation.Law} (mx : MomentBox b x) (r : ℕ) (hr : r < 64) :
    let m := (SurveyPropagation.moment x (orders[r]!))^(d.k-1)
    |m-value v.center[r]!|≤value v.radii[r]! ∧ m≤value v.top[r]! ∧ 0≤v.radii[r]! := by
  let p := powI b[r]! (d.k-1)
  have mem := coarse_contains (I.contains_powI (mx r hr) (d.k-1))
  have pos : r<b.size := tr.length ▸ hr
  have atcoord (f : Grid → ℤ) : ((inputPowers b d).map f)[r]! = f (toGrid p) := by
    rw [getElem!_pos _ r (by simpa only [inputPowers,Array.size_map] using pos)]
    simp only [inputPowers,Array.getElem_map,p,getElem!_pos b r pos]
  dsimp only
  rw [tr.center,tr.radii,tr.top,atcoord,atcoord,atcoord]
  exact ⟨midpoint_error mem,mem.2,radius_nonneg mem⟩

theorem rate_coordinate {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {d : Domain} (D : DomainFacts k i d)
    {b : Box} {v : InputBox} (tr : InputTrace b d v) {t : ℝ} (ht : t∈panelRegion k i) :
    |t*k-value v.q|≤value v.dq ∧ 0≤v.q ∧ 0≤v.dq := by
  have mem := coarse_contains (domain_rate hk i D ht)
  have cp : 0≤(toGrid (inputRate d)).lo := D.rate_nonneg
  rw [tr.rate,tr.variation]
  exact ⟨midpoint_error mem,mid_nonneg mem cp,radius_nonneg mem⟩

end SPA.Global
