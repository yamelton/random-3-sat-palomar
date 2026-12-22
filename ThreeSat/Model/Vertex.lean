module
public import ThreeSat.Model.Patterns
import all ThreeSat.Model.Patterns
public import ThreeSat.Law.Pinned
import all ThreeSat.Law.Pinned
@[expose] public section


/-! Delete the last labelled vertex of a fixed public class. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def count (a : T.L.A) (x : T.Profile) := T.L.counts (T.n x) a
def last (a : T.L.A) (x : T.Profile) := T.L.endRank a (T.n x)
def box (a : T.L.A) (x : T.Profile) := Side.block (T.last a x) (T.L.S.width a)
def matched (a : T.L.A) (x : T.Profile) (r : T.Graph) : T.L.Pattern a :=
  ⟨(T.L.all a).filter (fun j => (T.last a x,j) ∈ left r),mem_powerset.mpr (filter_subset _ _)⟩
def picked (a : T.L.A) (x : T.Profile) (z : T.Config) : T.L.Row a :=
  (refineAs (z.1.1 (T.last a x)),T.matched a x z.2)
def splitStar (a : T.L.A) (x : T.Profile) := cutLeft (β := T.R.V) (X := T.L.X)
  (Y := T.R.X) (T.last a x) (T.L.S.width a)

variable {a : T.L.A}

def jump (w : T.L.Row a) := inc (T.l w.1) (T.extra (T.L.removed w))
def after (w : T.L.Row a) := move (T.jump w)
def dropStar (a : T.L.A) (x : T.Profile) (z : T.Raw) : T.Record × T.Graph :=
  ((T.after (T.picked a x z.2) x,z.1,(T.splitStar a x z.2).1),(T.splitStar a x z.2).2)
def requests (w : T.L.Row a) (x : T.Profile) :=
  bunch (T.L.fresh a (T.n x)) w.2.val
def lists (w : T.L.Row a) (x : T.Profile) (p : T.Config) :=
  partners (stub T.L.S w.1) (T.R.S.colour p.1.2) (T.requests w x) (T.t x) p.2
def starChance (w : T.L.Row a) (x : T.Profile) :=
  chance (T.L.S.pools (T.n x)) (T.m x) (T.L.S.row w.1) (T.L.removed w)
def starBias (w : T.L.Row a) (x : T.Profile) :=
  (T.n x w.1:ℝ) / T.count a x * T.starChance w x

def vertex (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (a : T.L.A) :
    Sample T.C (T.L.Row a) T.Raw T.Record T.Graph where
  P := P
  g := T.trim G (T.count a)
  K := T.hidden I
  w x z := T.picked a x z.2
  d := T.jump
  edit := T.dropStar a
  L := T.record I
  M y w z := Law.draw (T.lists w y z.2.2)
  q := T.starBias

theorem count_pos {x : T.Profile} (hx : T.slack x) (a : T.L.A) :
    0 < T.count a x := collect_pos T.L.onto (fun i => hx.1 (T.l i)) a

theorem end_mem {x : T.Profile} (hx : T.slack x) (a : T.L.A) :
    T.last a x ∈ T.L.vertices (T.n x) :=
  mem_bank.mpr (Nat.sub_lt (T.count_pos hx a) (by decide : 0 < 1))

theorem pattern_eq_bunch (a : T.L.A) (x : T.Profile) (r : T.Graph) :
    pattern (T.box a x) r = bunch (T.last a x) (T.matched a x r).val := by
  ext p
  rcases p with ⟨u,i⟩
  letI : DecidableEq T.L.Port := fun x y => Classical.propDecidable (x = y)
  rw [pattern_eq,mem_inter,box,Side.mem_block]
  simp [matched,Face.all,bunch,and_assoc,eq_comm]
  aesop

theorem bunch_injective {α : Type} (u : α) : Function.Injective (bunch u) := by
  intro j j' he
  ext i
  have H := congrArg (fun s => (u,i) ∈ s) he
  simpa [bunch] using H

theorem picked_iff {x : T.Profile} (hx : T.slack x) {z : T.Config} (hz : 0 < (T.law x).atom z)
    (w : T.L.Row a) :
    T.picked a x z = w ↔
      z.1.1 (T.last a x) = w.1.val ∧
      wiresAt (T.last a x) (T.L.S.width a) z = bunch (T.last a x) w.2.val := by
  have hl := ((T.support hx.2.1 _).mp hz).left.allowed _ (T.end_mem hx a)
  have he := refineAs_eq (p := fun v => T.L.S.classOf v = a)
    (x := z.1.1 (T.last a x)) hl w.1
  change _ ↔ _ ∧ pattern (T.box a x) z.2 = _
  rw [T.pattern_eq_bunch, (bunch_injective _).eq_iff, ← Subtype.ext_iff,← he]
  exact Prod.ext_iff

theorem after_n (x : T.Profile) (w : T.L.Row a) :
    T.n (T.after w x) = dec w.1.val (T.n x) := T.n_del x _ _
theorem after_k (x : T.Profile) (w : T.L.Row a) :
    T.k (T.after w x) = T.k x := T.k_del x _ _
theorem after_m (x : T.Profile) (w : T.L.Row a) :
    T.m (T.after w x) = T.m x - T.L.removed w := T.m_del x _ _
theorem pre_n {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.n x = inc w.1.val (T.n (T.after w x)) := by
  rw [after_n]
  exact (dec_restore (x := T.n x) (i := w.1.val) (hx.1 _)).symm

theorem last_fresh {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.last a x = T.L.fresh a (T.n (T.after w x)) := by
  rw [last,T.pre_n hx w]
  exact T.L.end_inc _ w.1.property

theorem pre_vertices {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.L.vertices (T.n x) = insert (T.last a x) (T.L.vertices (T.n (T.after w x))) := by
  rw [T.pre_n hx w,T.last_fresh hx w]
  exact T.L.vertices_inc _ w.1.property

theorem last_new {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.last a x ∉ T.L.vertices (T.n (T.after w x)) := by
  rw [T.last_fresh hx w]
  exact T.L.not_mem _ _

theorem removed_le {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.L.removed w ≤ T.m x := le_trans (T.L.removed_le w) (hx.2.2.1 _)


end Template
end ThreeSat.Model
