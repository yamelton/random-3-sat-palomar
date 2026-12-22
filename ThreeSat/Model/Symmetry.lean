module
public import ThreeSat.Model.Switch
import all ThreeSat.Model.Switch
public import ThreeSat.Model.Barycentre
import all ThreeSat.Model.Barycentre
@[expose] public section


/-! Equivariance of a one-socket posterior and invariance of the
empirical array after exchanging two vertex ranks. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


theorem left_switch (a : T.L.A) (i : ℕ) (g : T.Public) (k : T.P.K) (p : T.L.Port) :
    liftPort (T.switch a i g.1) p ∈ T.leftPool k (T.movePublic a i g) ↔
      p ∈ T.leftPool k g := by
  let f := T.switch a i g.1
  have he : T.L.name (liftPort f p) = T.L.name p := by
    simp only [Face.name,liftPort,f,T.switch_class]
  have hi : liftPort f p ∈ T.vs g.1 ↔ p ∈ T.vs g.1 := by
    have H := lift_slots T.L.S (T.switch_inside a i g.1) (T.switch_class a i g.1)
    exact ⟨fun h => port_inv (T.switch_inv a i g.1) p ▸ H _ h,H _⟩
  letI : DecidableEq T.L.Port := fun x y => Classical.propDecidable (x = y)
  erw [leftPool,leftPool,mem_cell,mem_cell,freeL,freeL,Finset.mem_sdiff,Finset.mem_sdiff]
  change ((liftPort f p ∈ T.vs g.1 ∧ liftPort f p ∉ left (rename (liftPort f) g.2.2.1))
    ∧ T.L.name (liftPort f p) = k) ↔ _
  rw [mem_left_rename (port_inv (T.switch_inv a i g.1)),hi,he]

theorem right_switch (a : T.L.A) (i : ℕ) (g : T.Public) (k : T.P.K) :
    T.rightPool k (T.movePublic a i g) = T.rightPool k g := by
  simp only [rightPool,movePublic,freeR,right_rename]

theorem query_switch (a : T.L.A) (i : ℕ) (g : T.Public) (u : T.Kind)
    (hp : (T.leftPool u.2 g).Nonempty) :
    T.query u (T.movePublic a i g) = (T.query u g).map (T.moveSlot a i g.1) := by
  rw [query,query]
  split
  · have H := Law.draw_bij hp (liftPort (T.switch a i g.1)) (liftPort (T.switch a i g.1))
      (fun p h => (T.left_switch a i g u.2 p).mpr h) (fun p h =>
        ((T.left_switch a i g u.2 _).mp (by rwa [port_inv (T.switch_inv a i g.1) p])))
      (fun _ _ => port_inv (T.switch_inv a i g.1) _) (fun _ _ => port_inv (T.switch_inv a i g.1) _)
    rw [← H]
    rfl
  · rw [T.right_switch]; rfl

variable {T} {W : Window T.C} {b : ℕ} {a : T.L.A} {i : ℕ} {z : T.Record}

theorem message_switch (h : (T.sample W b).map (T.moveRecord a i) = T.sample W b)
    (hz : 0 < (T.sample W b).atom z) (p : T.Slot) :
    T.message W b (T.showAll (T.moveRecord a i z)) (T.moveSlot a i (T.summary z.1) p) =
      T.message W b (T.showAll z) p := by
  let f := T.colour (T.moveSlot a i (T.summary z.1) p)
  have he : ∀ y, T.showAll (T.moveRecord a i y) = T.showAll (T.moveRecord a i z) ↔
      T.showAll y = T.showAll z := by
    intro y
    rw [T.switch_view,T.switch_view,(T.movePublic_inv a i).injective.eq_iff]
  have H := Law.post_repr (T.sample W b) (T.moveRecord a i) T.showAll T.showAll
    (f ∘ T.moveRecord a i) f hz (fun y _ => he y) (fun _ _ => rfl)
  rw [h] at H
  refine H.trans (Law.map_congr _ ?_)
  intro x hx
  have hc := (posterior_cases (hz.trans_le ((T.sample W b).atom_le_map T.showAll z)) hx).2
  have hh : T.summary x.1 = T.summary z.1 := (Prod.mk.inj hc).1
  unfold f
  rw [Function.comp_apply,← hh]
  exact T.switch_colour _ _ _ _

theorem empirical_switch (h : (T.sample W b).map (T.moveRecord a i) = T.sample W b)
    (hz : 0 < (T.sample W b).atom z) (hp : ∀ k, (T.leftPool k (T.showAll z)).Nonempty) :
    T.empirical W b (T.showAll (T.moveRecord a i z)) = T.empirical W b (T.showAll z) := by
  funext u
  have he := T.query_switch a i (T.showAll z) u (hp u.2)
  rw [← T.switch_view] at he
  rw [empirical,empirical,he,Law.map_map]
  exact Law.map_congr _ fun p _ => message_switch h hz p


end Template
end ThreeSat.Model
