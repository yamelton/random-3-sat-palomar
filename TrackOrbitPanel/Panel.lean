module
public import TrackOrbitPanel.Trajectory
import all TrackOrbitPanel.Trajectory
@[expose] public section


namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (domain row)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def Passed (m : OrbitMatrices) (d : Domain) : Prop :=
  ∃ r, panelOrbit m d=some r ∧ r.entry=d.entry

private theorem panel_result (m : OrbitMatrices) (d : Domain) (x y : ThreeBox.Box)
    (inv z : I) (h₁ : orbitImage m d d.box=some (x,inv))
    (h₂ : below (rat (if d.k=3 then 6 else 19) (10^7)) (membershipSlack x d.inner)=true)
    (h₃ : forIn (m:=Option) [:d.entry] (⟨initialBox,inv⟩ : OrbitState)
      (update m d) = some ⟨y,z⟩)
    (h₄ : below (rat 1 (10^8)) (membershipSlack y d.inner)=true)
    (h₅ : below z (inverseCap d.k)=true) :
    Passed m d := by
  refine ⟨⟨d.k,d.index,d.entry,membershipSlack y d.inner,membershipSlack x d.inner,z⟩,?_,rfl⟩
  simp only [panelOrbit,h₁,h₂,Option.bind_eq_bind,Option.bind_some]
  change ((forIn (m:=Option) [:d.entry] (⟨initialBox,inv⟩ : OrbitState) (update m d)) >>= fun s =>
    do
      let e := membershipSlack s.1 d.inner
      guard (below (rat 1 (10^8)) e && below s.2 (inverseCap d.k))
      return (⟨d.k,d.index,d.entry,e,membershipSlack x d.inner,s.2⟩ : OrbitResult)) = _
  rw [h₃]
  simp only [Option.bind_eq_bind,Option.bind_some,h₄,h₅,Bool.and_self]
  rfl

theorem Finished.passed {a : Model} (ha : a.Exact) {k : ℕ} (hk : k=3 ∨ k=4)
    {i : ℕ} {c : Cell} (hc : c.test (row k i)=true) (h : Finished a k i c) :
    Passed a.matrices.read (domain k i) := by
  obtain ⟨x,y,hx,sx,hy,sy⟩ := h
  obtain ⟨iv,im,biv⟩ := Model.image ha hk hx
  obtain ⟨z,loop,bz⟩ := hy.loop ha hk biv
  rw [R.below_eq,imageCut_eq] at sx
  rw [R.below_eq,entryCut_eq] at sy
  apply panel_result _ _ (box x) (box y) iv z
  · rw [Cell.outer_eq hc]
    exact im
  · rw [Cell.inner_eq hc,slack_eq]
    exact sx
  · rw [Cell.steps_eq hc]
    exact loop
  · rw [Cell.inner_eq hc,slack_eq]
    exact sy
  · exact bz

end OrbitPanel

