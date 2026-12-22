module
public import ThreeSat.Model.EdgeLaw
import all ThreeSat.Model.EdgeLaw
public import ThreeSat.Matching.Invoice
import all ThreeSat.Matching.Invoice
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def edgeFull (y : T.EdgeEvent) : T.Public :=
  T.showAll (y.1,y.2.1,y.2.2.1)
def marked (y : T.EdgeEvent) : T.Wire := y.2.2.2
def edgePost (y : T.EdgeEvent) := T.showAll (T.edgeDrop y.1 y.2).1
def edgeBonus (k : T.P.K) (y : T.EdgeEvent) := log (T.edgeCount k y.1)
def edgeMark (k : T.P.K) (g : T.Public) := Law.draw (Matching.part T.L.name g.2.2.1 k)
def edgeUniform (k : T.P.K) (g : T.Public × Unit) :=
  Law.draw (choices T.L.name T.R.name (T.vs g.1.1) (T.vt g.1.1) k g.1.2.2.1)
def eraseAt (k : T.P.K) (g : T.Public) (e : T.Wire) : T.Public :=
  ((g.1.1,g.1.2.1,dec k g.1.2.2),g.2.1,snip g.2.2.1 e,g.2.2.2)
def plug {α β : Type} (e : α × β) (g : Edges α β) := insert e g

theorem plug_snip {α β : Type} {e : α × β} {g : Edges α β} (he : e ∈ g) :
    plug e (snip g e) = g := by
  unfold plug snip
  rw [insert_erase he]

def insertAt (k : T.P.K) (g : T.Public) (e : T.Wire) : T.Public :=
  ((g.1.1,g.1.2.1,inc k g.1.2.2),g.2.1,plug e g.2.2.1,g.2.2.2)

variable {P : Law T.Profile} {G : T.Profile → Prop} {I : T.Indices} {k : T.P.K}

theorem edge_start (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (k : T.P.K) :
    (T.edge P G I k).law.map T.edgeFull =
      ((T.edge P G I k).B.map Prod.fst).bind (T.view I) := by
  let S := T.edge P G I k
  have he : S.B.map Prod.fst = P.bias S.g := Law.joint_fst _ S.K
  change _ = (S.B.map Prod.fst).bind _
  rw [he]
  apply Law.ext
  intro f
  simp only [Sample.law,edge,Law.E_map,Law.E_joint,Law.E_bind,Law.E_prod,distinguish,
    edgeFull,view,record,hidden,Law.E_const]
  rfl

theorem edge_marked (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (k : T.P.K) :
    (T.edge P G I k).law.map (fun y => (T.edgeFull y,T.marked y)) =
      ((T.edge P G I k).law.map T.edgeFull).joint (T.edgeMark k) := by
  apply Law.ext
  intro f
  simp only [Sample.law,edge,Law.E_map,Law.E_joint,Law.E_prod,distinguish,
    edgeFull,edgeMark,marked,showAll,showPins,Law.E_const]

theorem edge_evidence (h : (T.edge P G I k).Correct) {y : T.EdgeEvent}
    (hy : 0 < (T.edge P G I k).law.atom y) :
    T.slack y.1 ∧ T.Valid y.1 y.2.2.1 ∧ y.2.2.2 ∈ Matching.part T.L.name y.2.2.1.2 k ∧
    T.P.f (T.which y.2.2) = k := by
  obtain ⟨hp,hq⟩ := (h.law_pos y).mp hy
  have hs : T.slack y.1 := (T.trim_pos hp.2).2.1
  have h₁ := (Law.prod_pos I (T.distinguish k y.1) y.2).mp hq
  obtain ⟨h₂,h₃⟩ := (T.edge_pos hs k _).mp h₁.2
  exact ⟨hs,h₂,h₃,T.known hs h₁.2⟩

theorem edge_rank (h : (T.edge P G I k).Correct) :
    (T.edge P G I k).law.condH T.edgeFull T.marked =
    (T.edge P G I k).law.E (T.edgeBonus k) := by
  rw [Law.condH_kernel _ _ _ (T.edge_marked P G I k),Law.E_map]
  apply Law.E_congr_pos
  intro y hy
  obtain ⟨_,hv,he,_⟩ := T.edge_evidence h hy
  change (Law.draw (Matching.part T.L.name y.2.2.1.2 k)).H = _
  rw [Law.draw_H ⟨_,he⟩,hv.publicFills.part_card]
  rfl

theorem edge_counts {x : T.Profile} (hx : T.slack x) {i : T.P.I} (hi : T.P.f i = k) :
    collect T.P.f (T.m (dec (T.e i) x)) = dec k (collect T.P.f (T.m x)) := by
  have h : T.m x = dec i (T.m x) + unitCount i :=
    (dec_restore (x := T.m x) (i := i) (hx.1 _)).symm
  rw [T.dec_e]
  conv_rhs => rw [h,collect_add,collect_unit,hi,dec,add_tsub_cancel_right]

theorem edge_erase (h : (T.edge P G I k).Correct) {y : T.EdgeEvent}
    (hy : 0 < (T.edge P G I k).law.atom y) :
    T.edgePost y = T.eraseAt k (T.edgeFull y) (T.marked y) := by
  obtain ⟨hs,_,_,hi⟩ := T.edge_evidence h hy
  simp only [edgePost,edgeDrop,showAll,summary,dec_l,dec_r,T.edge_counts hs hi,
    edgeFull,marked,eraseAt,showPins,splitEdge]

theorem edge_insert (h : (T.edge P G I k).Correct) {y : T.EdgeEvent}
    (hy : 0 < (T.edge P G I k).law.atom y) :
    T.insertAt k (T.edgePost y) (T.marked y) = T.edgeFull y := by
  obtain ⟨hs,_,he,_⟩ := T.edge_evidence h hy
  rw [T.edge_erase h hy]
  simp only [insertAt,eraseAt,edgeFull,showAll,summary,showPins,marked,
    plug_snip (mem_part.mp he).1,dec_restore (i := k) (x := collect T.P.f (T.m y.1))
      (T.edgeCount_pos hs k)]

theorem edge_invoice (h : (T.edge P G I k).Correct) {y : T.EdgeEvent}
    (hy : 0 < (T.edge P G I k).law.atom y) :
    0 < (T.edgeUniform k (T.edgePost y,())).atom (T.marked y) ∧
    T.code y.1 + T.edgeBonus k y - T.code ((T.edge P G I k).next y) =
      -log ((T.edgeUniform k (T.edgePost y,())).atom (T.marked y)) := by
  obtain ⟨hs,hv,he,hi⟩ := T.edge_evidence h hy
  let v := T.which y.2.2
  have hr : (T.edge P G I k).next y = dec (T.e v) y.1 := by
    change dec (T.e (T.edgeTag k y.2)) y.1 = _
    simp [edgeTag,refineAs,hi,v]
  have hc : collect T.P.f (T.m y.1) = dec k (collect T.P.f (T.m y.1)) + unitCount k :=
    (dec_restore (i := k) (x := collect T.P.f (T.m y.1)) (T.edgeCount_pos hs k)).symm
  have hp := hv.publicFills
  rw [hc] at hp
  have H := hp.edge_price he
  rw [← hc] at H
  rw [hr,T.edge_erase h hy]
  unfold code s t
  rw [dec_l,dec_r,T.edge_counts hs hi]
  exact H


end Template
end ThreeSat.Model
