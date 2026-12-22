module
public import ThreeSat.Model.Couple
import all ThreeSat.Model.Couple
public import ThreeSat.Matching.RenameWorld
import all ThreeSat.Matching.RenameWorld
@[expose] public section


/-! Exchange the last rank of a class with any specified rank. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def switch (a : T.L.A) (i : ℕ) (u : T.Counts) : T.L.V → T.L.V :=
  if i < u.1 a then Equiv.swap (a,u.1 a-1) (a,i) else id
def moveV (a : T.L.A) (i : ℕ) (u : T.Counts) :=
  Sum.map (T.switch a i u) (id : T.R.V → T.R.V)
def moveSlot (a : T.L.A) (i : ℕ) (u : T.Counts) := liftPort (T.moveV a i u)
def moveRecord (a : T.L.A) (i : ℕ) (z : T.Record) : T.Record :=
  (z.1,z.2.1.map (T.moveV a i (T.summary z.1)),
    renameWorld (T.switch a i (T.summary z.1)) z.2.2)
def movePublic (a : T.L.A) (i : ℕ) (g : T.Public) : T.Public :=
  (g.1,g.2.1.map (T.moveV a i g.1),rename (liftPort (T.switch a i g.1)) g.2.2.1,g.2.2.2)

variable (a : T.L.A) (i : ℕ) (u : T.Counts)

theorem switch_inv : Function.Involutive (T.switch a i u) := by
  intro v
  rw [switch]
  split <;> simp
theorem switch_class (v : T.L.V) : (T.switch a i u v).1 = v.1 := by
  rw [switch]
  split
  · by_cases hv : v = (a,i)
    · rw [hv,Equiv.swap_apply_right]
    by_cases hw : v = (a,u.1 a-1)
    · rw [hw,Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hw hv]
  · rfl

theorem switch_end {x : T.Profile} (hi : i < T.count a x) :
    T.switch a i (T.summary x) (T.last a x) = (a,i) := by
  change i < (T.summary x).1 a at hi
  rw [switch,if_pos hi]
  exact Equiv.swap_apply_left _ _

theorem switch_inside (v : T.L.V) (hv : v ∈ bank u.1) :
    T.switch a i u v ∈ bank u.1 := by
  rw [switch]
  split
  next h =>
    by_cases hl : v = (a,u.1 a-1)
    · rw [hl,Equiv.swap_apply_left]
      exact mem_bank.mpr h
    by_cases hr : v = (a,i)
    · rw [hr,Equiv.swap_apply_right]
      exact mem_bank.mpr (Nat.sub_lt (Nat.zero_lt_of_lt h) (by decide : 0 < 1))
    rw [Equiv.swap_apply_of_ne_of_ne hl hr]
    exact hv
  · exact hv

theorem switch_outside (v : T.L.V) (hv : v ∉ bank u.1) : T.switch a i u v = v := by
  rw [switch]
  split
  next h =>
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · rintro rfl
      exact hv (mem_bank.mpr (Nat.sub_lt (Nat.zero_lt_of_lt h) (by decide : 0 < 1)))
    · rintro rfl; exact hv (mem_bank.mpr h)
  · rfl

theorem moveV_inv : Function.Involutive (T.moveV a i u) := by
  rintro (v|v)
  · exact congrArg Sum.inl (T.switch_inv a i u v)
  · rfl

theorem movePublic_inv : Function.Involutive (T.movePublic a i) := by
  intro g
  simp only [movePublic,List.map_map,(T.moveV_inv a i g.1).comp_self,List.map_id_fun,
    rename_inv (port_inv (T.switch_inv a i g.1)) _]
  rfl

theorem switch_label (p : T.Mark) (v : T.V) :
    T.mark (T.moveV a i u v) (p.1 ∘ T.switch a i u,p.2) = T.mark v p := by
  cases v <;> simp [moveV,mark,T.switch_inv a i u _]

theorem switch_view (z : T.Record) :
    T.showAll (T.moveRecord a i z) = T.movePublic a i (T.showAll z) := by
  have he (v : T.V) := T.switch_label a i (T.summary z.1) z.2.2.1 v
  simp only [Function.comp_def] at he
  simp only [showAll,moveRecord,movePublic,showPins,renameWorld,Pin.read,List.map_map,
    Function.comp_def,he]

theorem switch_colour (z : T.Record) (p : T.Slot) :
    T.colour (T.moveSlot a i (T.summary z.1) p) (T.moveRecord a i z) = T.colour p z := by
  rw [colour,label,moveRecord,moveSlot,liftPort,renameWorld]
  simp only [T.switch_label]
  rfl

variable {T} {x : T.Profile} {b : ℕ}

theorem pins_switch (hx : T.fitsBox b x) (a : T.L.A) (i : ℕ) :
    (T.pins b).map (List.map (T.moveV a i (T.summary x))) = T.pins b := by
  let p := T.moveV a i (T.summary x)
  have he (v : T.V) (hv : v ∈ T.universeAt b) : p v ∈ T.universeAt b := by
    rcases v with v|v
    · change Sum.inl (T.switch a i (T.summary x) v) ∈ T.universeAt b
      by_cases h : v ∈ bank (T.summary x).1
      · simpa only [universeAt,Finset.inl_mem_disjSum] using
          T.L.range_of (n := T.n x) (fun j => hx (T.l j)) _
            (T.switch_inside a i (T.summary x) v h)
      · rw [T.switch_outside a i _ v h]; exact hv
    · exact hv
  have hi : (T.indices b).map p = T.indices b :=
    Law.draw_bij (T.nonempty b) p p he he (fun v _ => T.moveV_inv a i _ v)
      (fun v _ => T.moveV_inv a i _ v)
  rw [pins,pins_map,hi]

set_option maxHeartbeats 650000 in
theorem record_switch (hx : T.fitsBox b x) (hr : T.room x) (a : T.L.A) (i : ℕ) :
    (T.record (T.pins b) x).map (T.moveRecord a i) = T.record (T.pins b) x := by
  have hh : (T.law x).map (renameWorld (T.switch a i (T.summary x))) = T.law x :=
    (T.fits hr).rename_world (T.switch_inv a i (T.summary x))
      (T.switch_inside a i (T.summary x)) (T.switch_class a i (T.summary x))
  rw [record,hidden,Law.map_map]
  have H := Law.map_prod (T.pins b) (T.law x) (List.map (T.moveV a i (T.summary x)))
    (renameWorld (T.switch a i (T.summary x)))
  rw [pins_switch hx,hh] at H
  apply Law.ext
  intro f
  have hw := congrArg (fun P => Law.E P (fun z => f (x,z))) H
  simp only [Law.E_map] at hw
  simp only [Law.E_map,Function.comp_apply,moveRecord]
  exact hw

theorem Runs.switch {W : Window T.C} {ε : ℝ} (h : T.Runs W ε) :
    ∀ᶠ b in atTop, ∀ (a : T.L.A) (i : ℕ), ((T.sample W b).map (T.moveRecord a i)) = T.sample W b := by
  filter_upwards [W.cut_pos,eventually_across.mp (Runs.inside W),
    eventually_across.mp h.scales.slack] with b hb hf hs a i
  apply Law.ext
  intro f
  simp only [sample,Law.E_map,Law.E_bind]
  apply Law.E_congr_pos
  intro x hx
  exact congrArg (fun P : Law T.Record => P.E f)
    (record_switch (hf x (hb x hx)) (hs x (hb x hx)).2.1 a i)


end Template
end ThreeSat.Model
