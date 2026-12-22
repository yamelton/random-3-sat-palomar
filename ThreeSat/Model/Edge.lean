module
public import ThreeSat.Model.Prior
import all ThreeSat.Model.Prior
@[expose] public section


/-! A uniformly distinguished public edge. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


abbrev EdgeData := List T.V × T.Config × T.Wire
abbrev EdgeEvent := T.Profile × T.EdgeData

def edgeCount (k : T.P.K) (x : T.Profile) := collect T.P.f (T.m x) k
def which (z : T.Config × T.Wire) := T.L.S.colour z.1.1.1 z.2.1
def distinguish (k : T.P.K) (x : T.Profile) :=
  (T.law x).joint fun p => Law.draw (Matching.part T.L.name p.2 k)
def choosePair (x : T.Profile) (i : T.P.I) (z : T.Config) :=
  Law.draw (choices (T.L.S.colour z.1.1) (T.R.S.colour z.1.2) (T.s x) (T.t x) i z.2)
def splitEdge (y : T.Config × T.Wire) : T.Config × T.Wire :=
  ((y.1.1,snip y.1.2 y.2),y.2)
def edgeTag (k : T.P.K) (p : T.EdgeData) : T.P.Colour k := refineAs (T.which p.2)
def edgeDrop (x : T.Profile) (p : T.EdgeData) : T.Record × T.Wire :=
  ((dec (T.e (T.which p.2)) x,p.1,(T.splitEdge p.2).1),p.2.2)
def edgeBias (k : T.P.K) (i : T.P.Colour k) (x : T.Profile) :=
  (T.m x i:ℝ) / T.edgeCount k x
def edge (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (k : T.P.K) :
    Sample T.C (T.P.Colour k) T.EdgeData T.Record T.Wire where
  P := P
  g := T.trim G (T.edgeCount k)
  K x := I.prod (T.distinguish k x)
  w _ := T.edgeTag k
  d i := unitCount (T.e i)
  edit := T.edgeDrop
  L := T.record I
  M y i z := T.choosePair y i z.2.2
  q := T.edgeBias k

theorem edgeCount_pos {x : T.Profile} (hx : T.slack x) (k : T.P.K) :
    0 < T.edgeCount k x :=
  collect_pos T.P.onto (fun i => hx.1 (T.e i)) k

theorem edge_pos {x : T.Profile} (hx : T.slack x) (k : T.P.K) (p : T.Config × T.Wire) :
    0 < (T.distinguish k x).atom p ↔ T.Valid x p.1 ∧ p.2 ∈ Matching.part T.L.name p.1.2 k := by
  rw [distinguish,Law.joint_pos,T.support hx.2.1]
  apply and_congr_right
  intro h
  have hp : (Matching.part T.L.name p.1.2 k).Nonempty :=
    card_pos.mp ((h.publicFills.part_card k).symm ▸ T.edgeCount_pos hx k)
  exact Law.draw_pos hp _

theorem known {x : T.Profile} (hx : T.slack x) {k : T.P.K} {p : T.Config × T.Wire}
    (hp : 0 < (T.distinguish k x).atom p) : T.P.f (T.which p) = k := by
  obtain ⟨h,h'⟩ := (T.edge_pos hx k p).mp hp
  obtain ⟨he,hk⟩ := mem_part.mp h'
  exact (T.L.agrees h.left _ (mem_product.mp (h.fills.inside he)).1).trans hk

theorem distinguish_eq {x : T.Profile} (hx : T.room x) (k : T.P.K) :
    T.distinguish k x = (T.law x).joint
      (fun z => Law.draw (Matching.part (T.P.f ∘ T.L.S.colour z.1.1) z.2 k)) := by
  apply Law.ext
  intro f
  rw [distinguish,Law.E_joint,Law.E_joint]
  apply Law.E_congr_pos
  intro z hz
  have h := (T.support hx _).mp hz
  have he : Matching.part (T.P.f ∘ T.L.S.colour z.1.1) z.2 k =
      Matching.part T.L.name z.2 k := by
    ext e
    rw [mem_part,mem_part]
    exact and_congr_right fun hg => by
      rw [Function.comp_apply,T.L.agrees h.left e.1 (mem_product.mp (h.fills.inside hg)).1]
  rw [he]

theorem edge_slice {x : T.Profile} (hx : T.slack x) {k : T.P.K} (i : T.P.Colour k) :
    (T.distinguish k x).Slice (fun p => T.which p = i.val) T.splitEdge (T.edgeBias k i x)
      ((T.law (dec (T.e i) x)).joint (T.choosePair (dec (T.e i) x) i)) := by
  let v := i.val
  let m' := dec v (T.m x)
  have he : T.m x = m' + unitCount v := (dec_restore (i := v) (x := T.m x) (hx.1 _)).symm
  have hh := T.fits hx.2.1
  rw [he] at hh
  have H := hh.edge T.P.f
  rw [T.distinguish_eq hx.2.1]
  have hl : T.law (dec (T.e i) x) = planted T.L.S T.R.S Prod.fst Prod.fst
      (T.L.vertices (T.n x)) (T.R.vertices (T.k x)) (T.n x) (T.k x) m' := by
    rw [law,dec_l,dec_r,dec_e]
  rw [hl]
  unfold choosePair s t law edgeBias edgeCount
  rw [dec_l,dec_r,he]
  rw [show T.P.f v = k from i.property] at H
  exact H


end Template
end ThreeSat.Model
