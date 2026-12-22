module
public import ThreeSat.Model.EdgePublic
import all ThreeSat.Model.EdgePublic
@[expose] public section


/-! Exact edge decrement in the entropy calculus. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

variable {P : Law T.Profile} {G : T.Profile → Prop} {I : T.Indices} {k : T.P.K}

theorem edge_public (h : (T.edge P G I k).Correct) :
    (T.edge P G I k).Public T.showAll (fun _ => ()) T.edgeFull T.marked T.code
      (T.edgeUniform k) (T.edgeBonus k) (fun _ => 0) := by
  refine ⟨T.edge_start P G I k,T.edge_rank h,fun _ hy => (T.edge_invoice h hy).1,?_⟩
  intro y hy
  rw [sub_zero]
  exact (T.edge_invoice h hy).2

theorem edge_inverse (h : (T.edge P G I k).Correct)
    (x y : T.EdgeEvent) (hx : 0 < (T.edge P G I k).law.atom x)
    (hy : 0 < (T.edge P G I k).law.atom y) :
    ((T.edgeFull x,T.marked x) = (T.edgeFull y,T.marked y) ↔
      ((T.edgePost x,()),T.marked x) = ((T.edgePost y,()),T.marked y)) := by
  simp only [Prod.mk.injEq,and_true]
  constructor
  · intro h'
    exact ⟨by rw [T.edge_erase h hx,T.edge_erase h hy,h'.1,h'.2],h'.2⟩
  · intro h'
    exact ⟨by rw [← T.edge_insert h hx,← T.edge_insert h hy,h'.1,h'.2],h'.2⟩

theorem edge_gap (h : (T.edge P G I k).Correct) {b : ℕ}
    (hb : ∀ x, 0 < P.atom x → T.fitsBox b x) :
    (T.edge P G I k).gap (T.H I b) =
      (T.edge P G I k).expense T.showAll (fun _ => ()) (T.edgeUniform k) +
      (T.edge P G I k).spill (T.view I) := by
  refine Sample.gap_edge h (T.edge_public h) ?_ (T.edge_inverse h)
  intro y hy
  have hh := ((h.law_pos y).mp hy).1
  have hx := hb _ hh.1
  have hs : T.room y.1 := (T.trim_pos hh.2).2.1.2.1
  have ht : T.fitsBox b ((T.edge P G I k).next y) :=
    fun j => (Nat.sub_le _ _).trans (hx j)
  have he : T.room ((T.edge P G I k).next y) :=
    T.room_dec hs (T.edgeTag k y.2)
  rw [T.H_eq hx hs,T.H_eq ht he,cost,cost,add_sub_add_right_eq_sub]
  rfl


end Template
end ThreeSat.Model
