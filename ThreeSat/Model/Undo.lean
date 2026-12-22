module
public import ThreeSat.Model.Distinguish
import all ThreeSat.Model.Distinguish
public import ThreeSat.Model.Avoid
import all ThreeSat.Model.Avoid
@[expose] public section


/-! Away from the pin exception, the public data are equivalent to
the smaller public data together with the matched subset and partners. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def unionEdges {A B : Type} (p q : Edges A B) := p ∪ q
def restore (a : T.L.A) (r : T.Reading a) : T.Public :=
  let g := r.1.1
  ((inc a g.1.1,g.1.2.1,g.1.2.2 + T.L.publicPart r.1.2),
    g.2.1,unionEdges g.2.2.1 r.2,g.2.2.2)

def old (a : T.L.A) (z : T.Record) := (T.removeAt a z).2.1
def partOf (a : T.L.A) (z : T.Record) := (T.removeAt a z).1.2
def endSlot (a : T.L.A) (j : ℕ) (z : T.Record) := T.leftSlot (T.last a z.1,j)

theorem read_clear (xs : List T.V) (p : T.Mark) (v : T.L.V)
    (h : Sum.inl v ∉ xs) : Pin.read T.mark xs (clearLeft v p) = Pin.read T.mark xs p := by
  apply List.map_inj_left.mpr
  rintro (u|u) hu
  · have hn : u ≠ v := by rintro rfl; exact h hu
    simp [mark,clearLeft,setAt,hn]
  · rfl

variable {T} {a : T.L.A} {z : T.Record}

theorem restore_summary (hz : T.slack z.1) (a : T.L.A) :
    (T.restore a (T.readings a z)).1 = T.summary z.1 := by
  let w := T.picked a z.1 z.2.2
  have he := T.after_summary hz w
  have hl := T.removed_le hz w
  have hc : T.publicSize (T.after w z.1) + T.L.publicPart w.2 = T.publicSize z.1 := by
    rw [publicSize,after_m,collect_sub _ hl,T.L.removed_public]
    have hm : T.L.publicPart w.2 ≤ collect T.P.f (T.m z.1) := by
      rw [← T.L.removed_public w]
      exact fun _ => sum_le_sum fun _ _ => hl _
    exact tsub_add_cancel_of_le hm
  have hs : T.L.counts (T.n z.1) = inc a (T.L.counts (T.n (T.after w z.1))) := by
    rw [T.pre_n hz w,Face.counts_inc,w.1.property]
  change (inc a (T.L.counts (T.n (T.after w z.1))),T.R.counts (T.k (T.after w z.1)),
    T.publicSize (T.after w z.1)+T.L.publicPart w.2) = _
  rw [← hs,T.after_k,hc]
  rfl

theorem restore_ok (hz : T.slack z.1) (ht : ¬T.touched a z) :
    T.restore a (T.readings a z) = T.showAll z := by
  refine Prod.ext (restore_summary hz a) (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact Matching.rejoin (T.box a z.1) z.2.2.2
  · exact T.read_clear z.2.1 z.2.2.1 (T.last a z.1) ht

theorem same_reading {y : T.Record} (hy : T.slack y.1) (hz : T.slack z.1)
    (ht : ¬T.touched a z) :
    T.readings a y = T.readings a z ↔ T.showAll y = T.showAll z := by
  constructor
  · intro he
    have hc := (restore_summary hy a).symm.trans
      ((congrArg (fun r => (T.restore a r).1) he).trans (restore_summary hz a))
    have hx : T.last a y.1 = T.last a z.1 := by
      rw [last,last,Face.endRank,Face.endRank,(Prod.mk.inj hc).1]
    have hp : y.2.1 = z.2.1 := congrArg (fun r => r.1.1.2.1) he
    have hn : ¬T.touched a y := by unfold touched; rw [hx,hp]; exact ht
    rw [← restore_ok hy hn,← restore_ok hz ht,he]
  · exact fun he => T.decoded hy hz a he

theorem old_label (p : T.Slot) (hn : p.1 ≠ .inl (T.last a z.1)) :
    T.colour p (T.old a z) = T.colour p z := by
  rcases p with ⟨v|v,i⟩
  · have h : v ≠ T.last a z.1 := fun he => hn (congrArg Sum.inl he)
    change T.L.S.tag ((clearLeft (T.last a z.1) z.2.2.1).1 v) i = T.L.S.tag (z.2.2.1.1 v) i
    simp [clearLeft,setAt,h]
  · rfl


end Template
end ThreeSat.Model
