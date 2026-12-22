module
public import ThreeSat.Model.VertexScale
import all ThreeSat.Model.VertexScale
public import ThreeSat.Matching.Invoice
import all ThreeSat.Matching.Invoice
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def freshAt (a : T.L.A) (c : T.Counts) : T.L.V := (a,c.1 a)
def vertexUniform (a : T.L.A) (p : T.Public × T.L.Pattern a) :=
  Law.draw (partners T.L.name T.R.name (bunch (T.freshAt a p.1.1) p.2.val)
    (T.vt p.1.1) p.1.2.2.1)

def vertexLog (a : T.L.A) (y : T.Record) :=
  log (T.likelihood (T.matched a y.1 y.2.2.2) y.1)
def postStar (a : T.L.A) (y : T.Record) := T.showAll (T.dropStar a y.1 y.2).1
def starItem (a : T.L.A) (y : T.Record) := (T.dropStar a y.1 y.2).2

variable {a : T.L.A} {x : T.Profile}

theorem seen_batch (a : T.L.A) (w : T.L.Pattern a) (v : T.L.V) (hv : v.1 = a) :
    hist T.L.name (bunch v w.val) = T.L.publicPart w := by
  letI : DecidableEq T.L.V := fun x y => Classical.propDecidable (x = y)
  rw [bunch,hist_image _ (Prod.mk_right_injective v).injOn]
  exact hist_congr fun j _ => by simp [Face.name,hv]

theorem seen_block (a : T.L.A) :
    hist T.L.name (T.box a x) = hist (T.L.publicTag a) (T.L.all a) := by
  letI : DecidableEq T.L.V := fun x y => Classical.propDecidable (x = y)
  rw [box,Side.block_image,hist_image _ (Prod.mk_right_injective _).injOn]
  rfl

theorem after_public (hx : T.slack x) (w : T.L.Row a) :
    T.publicSize (T.after w x) = T.publicSize x - T.L.publicPart w.2 := by
  rw [publicSize,publicSize,after_m,collect_sub _ (T.removed_le hx w),T.L.removed_public]

theorem after_summary (hx : T.slack x) (w : T.L.Row a) :
    T.summary (T.after w x) =
    (dec a (T.L.counts (T.n x)),T.R.counts (T.k x),T.publicSize x - T.L.publicPart w.2) := by
  have he : T.L.counts (T.n (T.after w x)) = dec a (T.L.counts (T.n x)) := by
    conv_rhs => rw [T.pre_n hx w,Face.counts_inc,w.1.property,cancel]
  rw [summary,he,T.after_k]
  exact congrArg (fun m => (_,_,m)) (T.after_public hx w)

theorem split_slots (hx : T.slack x) (w : T.L.Row a) :
    T.s x = @Union.union _ (@Finset.instUnion T.L.Port
      (fun x y => Classical.propDecidable (x = y))) (T.s (T.after w x)) (T.box a x) := by
  have H := T.pre_vertices hx w
  letI : DecidableEq T.L.V := fun x y => Classical.propDecidable (x = y)
  have he : T.L.vertices (T.n x) = insert (T.last a x) (T.L.vertices (T.n (T.after w x))) := by
    rw [H]
    ext p
    simp
  rw [s,Face.sockets,he,slots_step']
  rfl

theorem vertex_price (hx : T.slack x) {z : T.Config} (hz : 0 < (T.law x).atom z)
    (w : T.L.Row a) (hw : T.picked a x z = w) :
    let j := bunch (T.last a x) w.2.val
    let U := Law.draw (partners T.L.name T.R.name j (T.t x) (far (T.box a x) z.2))
    0 < U.atom (near (T.box a x) z.2) ∧
    T.code x - T.code (T.after w x) =
      -log (U.atom (near (T.box a x) z.2)) - log (T.likelihood w.2 x) := by
  have h := (T.support hx.2.1 _).mp hz
  have hp := h.publicFills
  rw [T.split_slots hx w] at hp
  have hd : Disjoint (T.s (T.after w x)) (T.box a x) :=
    T.L.S.detached Prod.fst (T.last_new hx w)
  have he : pattern (T.box a x) z.2 = bunch (T.last a x) w.2.val :=
    ((T.picked_iff hx hz w).mp hw).2
  have H := hp.vertex_price hd he
  rw [← T.split_slots hx w,T.seen_batch a w.2 _ rfl,T.seen_block,h.visiblePools.1] at H
  have hs : T.t (T.after w x) = T.t x := by rw [t,t,after_k]
  change _ ∧ T.code x - Matching.code T.L.name T.R.name (T.s (T.after w x))
    (T.t (T.after w x)) (T.publicSize (T.after w x)) = _
  rw [T.after_public hx w,hs]
  exact H

theorem vertex_invoice (a : T.L.A) {y : T.Record} (hx : T.slack y.1)
    (hz : 0 < (T.law y.1).atom y.2.2) :
    let U := T.vertexUniform a (T.postStar a y,T.matched a y.1 y.2.2.2)
    0 < U.atom (T.starItem a y) ∧
    T.code y.1 - T.code (T.after (T.picked a y.1 y.2.2) y.1) =
      -log (U.atom (T.starItem a y)) - T.vertexLog a y := by
  let w := T.picked a y.1 y.2.2
  have hf : T.freshAt a (T.postStar a y).1 = T.last a y.1 := (T.last_fresh hx w).symm
  have ht : T.vt (T.postStar a y).1 = T.t y.1 := by
    change T.t (T.after w y.1) = _
    rw [t,t,after_k]
  have hu : T.vertexUniform a (T.postStar a y,T.matched a y.1 y.2.2.2) =
      Law.draw (partners T.L.name T.R.name (bunch (T.last a y.1) w.2.val)
        (T.t y.1) (far (T.box a y.1) y.2.2.2)) := by
    simp only [vertexUniform,hf,ht]
    rfl
  rw [hu]
  exact T.vertex_price hx hz w rfl


end Template
end ThreeSat.Model
