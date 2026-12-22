module
public import ThreeSat.Model.Slots
import all ThreeSat.Model.Slots
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single array serves both orientations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def reverseArray (Q : T.Array) : T.flip.Array := fun u => Q (!u.1,u.2)
def reverseSlot (p : T.Slot) : T.flip.Slot := (p.1.swap,p.2)

theorem restoreArray (Q : T.Array) : T.flip.reverseArray (T.reverseArray Q) = Q := by
  funext u
  simp only [reverseArray,Bool.not_not]
  rfl

theorem reverse_colour (s : T.Slot) (z : T.Record) :
    T.flip.colour (T.reverseSlot s) (T.reverseRecord z) = T.colour s z := by
  rcases s with ⟨v|v,j⟩ <;> rfl

theorem reverse_query (u : T.Kind) (g : T.Public) :
    T.flip.query u (T.reversePublic g) =
      (T.query (!u.1,u.2) g).map T.reverseSlot := by
  have he : T.flip.rightPool u.2 (T.reversePublic g) = T.leftPool u.2 g := by
    have H := exchangeFree (T.vs g.1) (exchange g.2.2.1)
    rw [reexchange] at H
    exact congrArg (fun s => cell T.L.name s u.2) H.symm
  have he' : T.flip.leftPool u.2 (T.reversePublic g) = T.rightPool u.2 g :=
    congrArg (fun s => cell T.R.name s u.2) (exchangeFree (T.vt g.1) g.2.2.1)
  rcases u with ⟨b,k⟩
  cases b
  · simp only [query,Bool.not_false,if_true,Bool.false_eq_true,if_false] at *
    rw [he]
    rfl
  · simp only [query,Bool.not_true,if_true,Bool.false_eq_true,if_false] at *
    rw [he']
    rfl

variable {T} {W : Window T.C} {ε : ℝ} {b : ℕ}

theorem Runs.flip_sample (h : T.Runs W ε) :
    ∀ᶠ b in atTop, T.flip.sample W b = (T.sample W b).map T.reverseRecord := by
  filter_upwards [W.cut_pos,eventually_across.mp h.scales.slack] with b hb hs
  have hp := congrFun T.reverse_pins b
  rw [Function.comp_apply] at hp
  unfold sample; rw [← hp]
  apply Law.ext
  intro f
  rw [Law.E_map,Law.E_bind,Law.E_bind]
  apply Law.E_congr_pos
  intro x hx
  rw [← T.flip_record (hs x (hb x hx)).2.1]
  rfl

theorem flip_message (he : T.flip.sample W b = (T.sample W b).map T.reverseRecord)
    {g : T.Public} (hg : 0 < (T.seen W b).atom g) (s : T.Slot) :
    T.flip.message W b (T.reversePublic g) (T.reverseSlot s) = T.message W b g s := by
  obtain ⟨z,hz,rfl⟩ := seen_cases hg
  unfold message posterior; rw [he,← T.flip_show]
  apply Law.post_repr _ _ _ _ _ _ hz
  · intro y _
    have hi : Function.Injective T.reversePublic := Function.LeftInverse.injective T.restorePublic
    rw [T.flip_show,T.flip_show,hi.eq_iff]
  · exact fun y _ => T.reverse_colour s y

theorem flip_empirical (he : T.flip.sample W b = (T.sample W b).map T.reverseRecord)
    {g : T.Public} (hg : 0 < (T.seen W b).atom g) :
    T.flip.empirical W b (T.reversePublic g) = T.reverseArray (T.empirical W b g) := by
  funext u
  unfold empirical reverseArray; rw [T.reverse_query,Law.map_map]
  exact Law.map_congr _ fun s _ => flip_message he hg s

theorem Runs.flip_mean (h : T.Runs W ε) (f : T.flip.Array → ℝ) :
    ∀ᶠ b in atTop, (T.flip.seen W b).E (fun g => f (T.flip.empirical W b g)) =
      (T.seen W b).E (fun g => f (T.reverseArray (T.empirical W b g))) := by
  filter_upwards [h.flip_sample] with b hb
  unfold seen; rw [hb,Law.E_map,Law.E_map,Law.E_map]
  apply Law.E_congr_pos
  intro z hz
  rw [T.flip_show,flip_empirical hb (hz.trans_le ((T.sample W b).atom_le_map T.showAll z))]


end Template
end ThreeSat.Model
