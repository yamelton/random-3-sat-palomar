module
public import ThreeSat.Survey.Tuple
import all ThreeSat.Survey.Tuple
@[expose] public section


/-! A variable makes a decision only on a consistent configuration.
This also gives the protection rule for a corrected configuration. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

def Mark (a : Board) (c : Configuration) (d : Bool) :=
  (∃ i ∈ a.ports, c i ≠ .C) ∧ ∀ i ∈ a.ports, (c i = .A ↔ a.sign i ≠ d)

def act : Decision := fun z =>
  if h : ∃ d, Mark z.1.1 z.2 d then some h.choose else none

theorem ignore_history : Blind act := fun _ => rfl

theorem act_mark {a : Board} {c : Configuration} {d : Bool} (h : Mark a c d)
    (t : Row Hist) : act ((a,t),c) = some d := by
  have he : ∃ e, Mark a c e := ⟨d,h⟩
  change (if h : ∃ e, Mark a c e then some h.choose else none) = some d
  rw [dif_pos he]
  obtain ⟨i,hi,_⟩ := h.1
  have hv := (he.choose_spec.2 i hi).symm.trans (h.2 i hi)
  congr 1
  cases hs : a.sign i <;> cases ht : he.choose <;> cases d <;> simp_all

theorem act_safe {a : Board} {c : Configuration} {i : ℕ} (hi : i ∈ a.ports)
    (t : Row Hist) (h : falseAt act (((a,t),c),i)) : c i = .A := by
  simp only [falseAt,act] at h
  split at h
  · rename_i he
    exact (he.choose_spec.2 i hi).mpr (by rw [Option.some.inj h]; simp)
  contradiction

theorem act_none {a : Board} {c : Configuration} (t : Row Hist)
    (h : ∀ i ∈ a.ports, c i = .C) : act ((a,t),c) = none := by
  simp only [act]
  split
  · rename_i he
    obtain ⟨i,hi,hu⟩ := he.choose_spec.1
    exact False.elim (hu (h i hi))
  · rfl

def pointed (v : Focus) (t : Row Hist) (c : Configuration) : Point :=
  (((v.board,t),c),v.root)

def pos (b : Bool) (v : Focus) (t : Row Hist) (s : State) (x : Bits) :=
  pointed v t (patch b v s x)

theorem forced_act {v : Focus} (hv : v.fits) (t : Row Hist) (x : Bits) :
    falseAt act (pos true v t .A x) := by
  apply act_mark (c := forced v x) (a := v.board) (d := !same v) _ t
  refine ⟨⟨v.root,hv,?_⟩,?_⟩
  · rw [forced,Law.trim_val _ hv,if_pos (show v.board.sign v.root = same v by rfl)]
    decide
  intro i hi
  rw [forced,Law.trim_val _ hi]
  cases v.board.sign i <;> cases same v <;> cases x i <;> decide

theorem clear_act {v : Focus} (hv : v.fits) (t : Row Hist) {x : Bits}
    (hx : event true v false x) : ¬ falseAt act (pos true v t .C x) := by
  intro h
  have he := act_safe (c := patch true v .C x) hv t h
  rw [self (s := .C) hv hx] at he
  contradiction

def empty (s : Finset ℕ) (x : Bits) := ∀ j ∈ s, x j = false

theorem empty_plug {v : Focus} (hv : v.fits) (x : Bits) (y : Bool) :
    empty v.board.ports (plug v y x) ↔ y = false ∧ empty v.rest x := by
  constructor
  · intro h
    exact ⟨by simpa [plug] using h _ hv, fun i hi => by
      simpa only [plug,Function.update_of_ne (Focus.other hi)] using h i (mem_of_mem_erase hi)⟩
  · rintro ⟨h,h'⟩ i hi
    by_cases he : i = v.root
    · subst i; rw [plug,Function.update_self,h]
    rw [plug,Function.update_of_ne he]
    exact h' i (mem_erase.mpr ⟨he,hi⟩)

theorem quiet_emit {a : Board} {x : Bits} (hx : empty a.ports x)
    {i : ℕ} (hi : i ∈ a.ports) : emit true a x i = .C := by
  have hh (d : Bool) : silent a.ports a d x := fun j hj _ => hx j hj
  simp [emit_at hi,hx i hi,trigger,hh]

theorem active_emit {a : Board} {x : Bits} {d : Bool}
    (hq : silent a.ports a (!d) x) (hx : ¬empty a.ports x) {i : ℕ} (hi : i ∈ a.ports) :
    emit true a x i = if a.sign i = d then if x i then .B else .C else .A := by
  rw [emit_at hi]
  by_cases hd : a.sign i = d
  · simp [hd,trigger,hq,into,out]
  have hn : a.sign i = !d := by cases h : a.sign i <;> cases d <;> simp_all
  have hm : ¬ silent a.ports a d x := fun h => hx ((silent_both _ _ _ _).mp ⟨h,hq⟩)
  simp [hq i hi hn,trigger,hn,hm,out]

theorem active_act {a : Board} {x : Bits} {d : Bool}
    (hq : silent a.ports a (!d) x) (hx : ¬empty a.ports x) (t : Row Hist) :
    act ((a,t),emit true a x) = some d := by
  apply act_mark
  refine ⟨?_,fun i hi => by
    rw [active_emit hq hx hi]; split_ifs <;> simp_all⟩
  unfold empty at hx
  push Not at hx
  obtain ⟨i,hi,hx⟩ := hx
  exact ⟨i,hi,by simp [emit_at hi,Bool.eq_true_of_not_eq_false hx,into,out]⟩

theorem quiet_act {v : Focus} (hv : v.fits) (t : Row Hist) {x : Bits} (hx : empty v.rest x) :
    act (pos true v t .C x).1 = none :=
  act_none (c := emit true v.board (plug v false x)) t fun _ hi =>
    quiet_emit ((empty_plug hv _ _).mpr ⟨rfl,hx⟩) hi

theorem cool_act {v : Focus} (hv : v.fits) (t : Row Hist) {x : Bits}
    (hx : event true v false x) (y : Bool) (he : ¬(y = false ∧ empty v.rest x)) :
    act ((v.board,t),emit true v.board (plug v y x)) = some (same v) :=
  active_act ((quiet_plug hv x _ _).mpr ⟨by simp,hx⟩) (mt (empty_plug hv x y).mp he) _

end ThreeSat.Survey
