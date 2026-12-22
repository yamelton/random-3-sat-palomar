module
public import ThreeSat.Model.Couple
import all ThreeSat.Model.Couple
public import ThreeSat.Model.Barycentre
import all ThreeSat.Model.Barycentre
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A one-vertex edit changes a public pool by at most the degree. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


variable {A B I : Type} {s u : Finset A} {t : Finset B} {r : Edges A B}

theorem left_far (u : Finset A) (r : Edges A B) : left (far u r) = left r \ u := by
  ext p
  simp only [left_some,mem_far,Finset.mem_sdiff]
  exact ⟨fun ⟨y,hp,hn⟩ => ⟨⟨y,hp⟩,hn⟩,fun ⟨⟨y,hp⟩,hn⟩ => ⟨y,hp,hn⟩⟩

theorem edit_left (f : A → I) (k : I) (hd : Disjoint s u) (r : Edges A B) :
    cell f (freeL s (far u r)) k ⊆ cell f (freeL (s ∪ u) r) k ∧
    (cell f (freeL (s ∪ u) r) k).card ≤ (cell f (freeL s (far u r)) k).card + u.card := by
  rw [freeL,freeL,left_far]
  constructor
  · intro p hp
    obtain ⟨hp,hk⟩ := mem_cell.mp hp
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
    exact mem_cell.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hs,
      fun he => hn (mem_sdiff.mpr ⟨he,disjoint_left.mp hd hs⟩)⟩,hk⟩
  apply le_trans _ (card_union_le _ u)
  apply card_le_card
  intro p hp
  obtain ⟨hp,hk⟩ := mem_cell.mp hp
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
  rcases mem_union.mp hs with h|h
  · exact mem_union_left _ (mem_cell.mpr ⟨mem_sdiff.mpr ⟨h,fun he => hn
      (mem_sdiff.mp he).1⟩,hk⟩)
  · exact mem_union_right _ h

theorem edit_right (f : B → I) (k : I) (u : Finset A) (h : Matching.Valid s t r) :
    cell f (freeR t r) k ⊆ cell f (freeR t (far u r)) k ∧
    (cell f (freeR t (far u r)) k).card ≤ (cell f (freeR t r) k).card + u.card := by
  have hn : (right (near u r)).card ≤ u.card := by
    have hh : Matching.Valid s t (near u r) := h.subset (fun _ he => (mem_near.mp he).1)
    rw [hh.right_card,← hh.left_card,← pattern,pattern_eq]
    exact card_le_card inter_subset_left
  have H := congrArg right (Matching.rejoin u r)
  rw [right,image_union] at H
  rw [freeR,freeR,← H]
  constructor
  · intro p hp
    obtain ⟨hp,hk⟩ := mem_cell.mp hp
    obtain ⟨ht,hh⟩ := mem_sdiff.mp hp
    exact mem_cell.mpr ⟨mem_sdiff.mpr ⟨ht,fun h => hh (mem_union_left _ h)⟩,hk⟩
  refine le_trans ?_ (add_le_add_right hn _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨hp,hk⟩ := mem_cell.mp hp
  obtain ⟨ht,hh⟩ := mem_sdiff.mp hp
  by_cases hv : p ∈ right (near u r)
  · exact mem_union_right _ hv
  · exact mem_union_left _ (mem_cell.mpr ⟨mem_sdiff.mpr ⟨ht,
      fun he => (mem_union.mp he).elim hh hv⟩,hk⟩)

theorem edit_cost [Nonempty A] {s t : Finset A} {d : ℕ} (hs : s.Nonempty)
    (h : s ⊆ t) (hd : t.card ≤ s.card + d) :
    (Law.draw s).tv (Law.draw t) ≤ (d:ℝ) / t.card := by
  have H := sample_tv hs id Function.injective_id.injOn (fun _ hx => h hx)
  rw [Law.map_id] at H
  have hp : (0:ℝ) < t.card := by exact_mod_cast (hs.mono h).card_pos
  apply H.trans
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp,one_mul,add_comm]
  exact_mod_cast hd

namespace Template
variable {T : Template} {a : T.L.A} {z : T.Record}

theorem left_edit (h : T.slack z.1) (a : T.L.A) (k : T.P.K) :
    T.leftPool k (T.oldAt a z) ⊆ T.leftPool k (T.showAll z) ∧
    (T.leftPool k (T.showAll z)).card ≤
      (T.leftPool k (T.oldAt a z)).card + T.L.S.width a := by
  let w := T.picked a z.1 z.2.2
  have hd : Disjoint (T.s (T.after w z.1)) (T.box a z.1) :=
    T.L.S.detached Prod.fst (T.last_new h w)
  have he := edit_left T.L.name k hd z.2.2.2
  rw [← T.split_slots h w,show (T.box a z.1).card = T.L.S.width a from Side.block_size _ _] at he
  exact he

theorem right_edit (hv : T.Valid z.1 z.2.2) (a : T.L.A) (k : T.P.K) :
    T.rightPool k (T.showAll z) ⊆ T.rightPool k (T.oldAt a z) ∧
    (T.rightPool k (T.oldAt a z)).card ≤
      (T.rightPool k (T.showAll z)).card + T.L.S.width a := by
  have he := edit_right T.R.name k (T.box a z.1) hv.fills.toValid
  rw [show (T.box a z.1).card = T.L.S.width a from Side.block_size _ _] at he
  have ht : T.vt (T.oldAt a z).1 = T.t z.1 := by
    change T.R.sockets (T.k (T.after (T.picked a z.1 z.2.2) z.1)) = _
    rw [T.after_k]; rfl
  unfold rightPool
  rw [ht]
  exact he


end Template
end ThreeSat.Model
