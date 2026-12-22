module
public import ThreeSat.Explore.Totals
import all ThreeSat.Explore.Totals
@[expose] public section


/-! Transfer from the actual formula to tests on the original ports. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} {F : Format T} {w : T.L.X → Option Bool}
    {x : T.Profile} {z : T.Config} {n m : ℕ} [NeZero n] [NeZero m]
    {c : Fin n → T.L.A} {d : Fin m → T.R.A} {f : Text n m}


def Protected (F : Format T) (w : T.L.X → Option Bool) : Prop :=
  ∀ y : T.R.X, ∃ j : Fin 3, ∀ a i, i ∈ slots T.L a →
    T.L.S.tag a i = T.R.S.tag y j.val → ¬ F.terminal (T.L.S.classOf a) → ¬negates F w a i

def Position (d : Fin m → T.R.A) (b : Fin m) (j : Fin 3) : T.R.Port :=
  (locate d b,j.val)

def good (F : Format T) (z : T.Config) (d : Fin m → T.R.A) (b : Fin m) :=
  ∀ j, ∃ p, (p,Position (T := T) d b j) ∈ z.2 ∧ ¬F.terminal p.1.1

def value (w : T.L.X → Option Bool) (z : T.Config) (c : Fin n → T.L.A)
    (v : Fin n) := w (z.1.1 (locate c v))

structure Shown (F : Format T) (x : T.Profile) (z : T.Config)
    (c : Fin n → T.L.A) (d : Fin m → T.R.A) (f : Text n m) : Prop where
  valid : T.Valid x z
  lhs : hist c univ = (T.summary x).1
  rhs : hist d univ = (T.summary x).2.1
  text : (publish c d z.2).Extends F.D f

namespace Shown

variable (h : Shown F x z c d f) {p : T.L.Port} {q : T.R.Port} {b : Fin m} {j : Fin 3}
include h

theorem clause (b : Fin m) (j : Fin 3) :
    Position (T := T) d b j ∈ T.t x :=
  (T.R.S.mem_slots Prod.fst).mpr ⟨(locate_ok h.rhs b).1,by
    rw [F.three]; exact j.isLt⟩

theorem pos_eq (b : Fin m) (j : Fin 3) :
    putR d (Position (T := T) d b j) = (b,j) :=
  Prod.ext (locate_ok h.rhs b).2.1 (index_val _)

theorem index_eq (hq : q ∈ T.t x) :
    Position (T := T) d (number d q.1) (index q.2) = q := by
  obtain ⟨hv,hi⟩ := (T.R.S.mem_slots Prod.fst).mp hq
  rw [F.three] at hi
  exact Prod.ext (locate_num h.rhs hv) (val_index hi)

theorem tag (hp : (p,q) ∈ z.2) :
    T.L.S.tag (z.1.1 p.1) p.2 = T.R.S.tag (z.1.2 q.1) q.2 := h.valid.fills.agree _ hp

theorem marked (hp : (p,q) ∈ z.2) :
    p ∈ T.s x ∧ p.1 ∈ T.L.vertices (T.n x) ∧ T.L.S.classOf (z.1.1 p.1) = p.1.1 ∧
      p.2 ∈ slots T.L (z.1.1 p.1) := by
  have hh := (mem_product.mp (h.valid.fills.inside hp)).1
  obtain ⟨hv,hi⟩ := (T.L.S.mem_slots Prod.fst).mp hh
  have he := h.valid.left.allowed _ hv
  exact ⟨hh,hv,he,mem_range.mpr (by rw [he]; exact hi)⟩

theorem assigned (w : T.L.X → Option Bool) (hp : (p,Position (T := T) d b j) ∈ z.2) :
    (toFormula f b).1 j = number c p.1 ∧
    (toFormula f b).2 j = F.sign (T.L.S.classOf (z.1.1 p.1)) p.2 ∧
    value w z c ((toFormula f b).1 j) = w (z.1.1 p.1) := by
  have hu := h.text (b,j) (putL c p) (pub_iff.mpr ⟨_,_,hp,h.pos_eq _ _,rfl⟩)
  have he := (numbers h.lhs).active _ (h.marked hp).2.1
  change f (b,j) = (number c p.1,F.sign (c (number c p.1)) p.2) at hu
  rw [he,← (h.marked hp).2.2.1] at hu
  refine ⟨congrArg Prod.fst hu,congrArg Prod.snd hu,?_⟩
  change w (z.1.1 (locate c (f (b,j)).1)) = _
  rw [hu,locate_num h.lhs (h.marked hp).2.1]

def residual (F : Format T) (w : T.L.X → Option Bool) (z : T.Config)
    (c : Fin n → T.L.A) (d : Fin m → T.R.A) (f : Text n m) :=
  Peel.residual (toFormula f) (value w z c) (good F z d)

theorem not_hit (hp : (p,Position (T := T) d b j) ∈ z.2) (hr : residual F w z c d f b) :
    negates F w (z.1.1 p.1) p.2 ∨ w (z.1.1 p.1) = none := by
  obtain ⟨_,hs,hw⟩ := h.assigned w hp
  have hh : w (z.1.1 p.1) ≠ some (F.sign (T.L.S.classOf (z.1.1 p.1)) p.2) :=
    fun e => hr.2 ⟨j,hw.trans (e.trans (congrArg some hs.symm))⟩
  unfold negates
  cases e : w (z.1.1 p.1) with
  | none => exact .inr rfl
  | some a =>
    left
    cases a <;> cases he : F.sign (T.L.S.classOf (z.1.1 p.1)) p.2 <;> simp_all

theorem any_free (hs : Protected F w) (hr : residual F w z c d f b) :
    ∃ (j : Fin 3) (p : T.L.Port), (p,Position (T := T) d b j) ∈ z.2 ∧ w (z.1.1 p.1) = none := by
  obtain ⟨j,hj⟩ := hs (z.1.2 (locate d b))
  obtain ⟨p,hp,ht⟩ := hr.1 j
  obtain ⟨_,_,hc,hi⟩ := h.marked hp
  exact ⟨j,p,hp,(h.not_hit hp hr).resolve_left (hj _ _ hi (h.tag hp) (by rwa [hc]))⟩

end Shown

end ThreeSat.Explore
