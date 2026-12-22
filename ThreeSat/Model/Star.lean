module
public import ThreeSat.Model.Group
import all ThreeSat.Model.Group
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


variable {a : T.L.A}

def starRequest (j : T.L.Pattern a) : T.Insertion j.val (T.L.Tuple a) T.Graph where
  prior := T.L.prior a
  kind i := (false,T.L.publicTag a i)
  ask y i := T.L.S.tag y i
  correct y i := by
    have hh := mem_range.mp (T.L.allowed j i.property)
    have h := T.L.visible y i (by rwa [y.property])
    rw [y.property] at h
    exact h
  kernel y z := Law.draw (T.lists (y,j) z.1 z.2.2)
  uniform g := T.vertexUniform a (g,j)
  pick g p i := T.rightSlot (mate p (T.freshAt a g.1,i.val))

def starPrice (j : T.L.Pattern a) (y : T.L.Tuple a) (x : T.Profile) :=
  (ways (collect T.P.f (T.flip.openings x)) (T.L.publicPart j):ℝ) /
    ways (T.flip.openings x) (T.L.removed (y,j))

def starCollision (j : T.L.Pattern a) (x : T.Profile) :=
  1 - (ways (collect T.P.f (T.flip.openings x)) (T.L.publicPart j):ℝ) /
    (∏ i ∈ j.val, (collect T.P.f (T.flip.openings x) (T.L.publicTag a i):ℝ))

theorem star_weight (j : T.L.Pattern a) (y : T.L.Tuple a) :
    (T.starRequest j).weight y = ∏ i ∈ j.val, T.P.inverse (T.L.S.tag y i) :=
  prod_coe_sort j.val (fun i => T.P.inverse (T.L.S.tag y i))

def options (j : T.L.Pattern a) (z : T.Record) :=
  partners T.L.name T.R.name (bunch (T.L.fresh a (T.n z.1)) j.val) (T.t z.1) z.2.2.2

def enough (x : T.Profile) := ∀ y, T.L.S.row y ≤ T.flip.openings x

variable {T} {z : T.Record}

theorem fresh_public (w : T.L.Row a) (x : T.Profile) (p : T.L.Port)
    (hp : p ∈ T.requests w x) : T.P.f (stub T.L.S w.1 p) = T.L.name p := by
  letI : DecidableEq T.L.V := fun v w => Classical.propDecidable (v = w)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have he := T.L.visible w.1 i (by
    rw [w.1.property]
    exact mem_range.mp (T.L.allowed w.2 hi))
  rw [w.1.property] at he
  exact he

theorem public_version (hv : T.Valid z.1 z.2.2) (w : T.L.Row a) :
    partners (T.P.f ∘ stub T.L.S w.1) (T.P.f ∘ T.R.S.colour z.2.2.1.2)
      (T.requests w z.1) (T.t z.1) z.2.2.2 = T.options w.2 z := by
  have ha := fresh_public w z.1
  have hb (p : T.R.Port) (hp : p ∈ freeR (T.t z.1) z.2.2.2) :=
    T.R.agrees hv.right p (freeR_sub _ _ hp)
  unfold partners
  rw [batch_congr (a := T.P.f ∘ stub T.L.S w.1) (a₀ := T.L.name)
    (b := T.P.f ∘ T.R.S.colour z.2.2.1.2) (b₀ := T.R.name) ha hb,
    hist_congr (a := T.P.f ∘ stub T.L.S w.1) (a' := T.L.name) ha]
  rfl

theorem lists_sub (hv : T.Valid z.1 z.2.2) (w : T.L.Row a) :
    T.lists w z.1 z.2.2 ⊆ T.options w.2 z := by
  rw [← public_version hv w]
  exact partners_sub _ _ _ _ _ _

theorem lists_count (hv : T.Valid z.1 z.2.2) (w : T.L.Row a) :
    (T.lists w z.1 z.2.2).card = ways (T.flip.openings z.1) (T.L.removed w) := by
  rw [lists,partners,full_card,hv.fills.free_right,hv.tags.2,requests,bunch_hist]
  rfl

theorem lists_pos (hv : T.Valid z.1 z.2.2) (h : T.enough z.1) (w : T.L.Row a) :
    (T.lists w z.1 z.2.2).Nonempty :=
  card_pos.mp (by rw [lists_count hv]; exact ways_pos ((T.L.removed_le w).trans (h _)))

theorem options_pos (hv : T.Valid z.1 z.2.2) (h : T.enough z.1) (j : T.L.Pattern a) :
    (T.options j z).Nonempty :=
  by
    obtain ⟨y⟩ := (inferInstance : Nonempty (T.L.Tuple a))
    exact (lists_pos hv h (y,j)).mono (lists_sub hv (y,j))

theorem free_count (hv : T.Valid z.1 z.2.2) :
    hist T.R.name (freeR (T.t z.1) z.2.2.2) = collect T.P.f (T.flip.openings z.1) := by
  have h := hv.fills.feasible.2
  rw [hv.tags.2] at h
  rw [hv.publicFills.free_right,hv.visiblePools.2,← collect_sub _ h]
  rfl

theorem options_count (hv : T.Valid z.1 z.2.2) (j : T.L.Pattern a) :
    (T.options j z).card = ways (collect T.P.f (T.flip.openings z.1)) (T.L.publicPart j) := by
  rw [options,partners,full_card,free_count hv,T.seen_batch a j _ rfl]
  rfl

theorem options_ratio (hv : T.Valid z.1 z.2.2) (w : T.L.Row a) :
    ((T.options w.2 z).card:ℝ) / (T.lists w z.1 z.2.2).card = T.starPrice w.2 w.1 z.1 := by
  rw [options_count hv,lists_count hv]
  rfl

theorem options_iff (hv : T.Valid z.1 z.2.2) (j : T.L.Pattern a) (y : T.L.Tuple a)
    {p : T.Graph} (hp : p ∈ T.options j z) : p ∈ T.lists (y,j) z.1 z.2.2 ↔
      ((T.starRequest j).lab (T.showAll z) p (y,z)).2 = (T.starRequest j).ask y := by
  have hh := hp
  rw [← public_version hv (y,j)] at hh
  refine (partners_iff hh).trans ?_
  exact group_agree hp (T.L.S.tag y) (T.R.S.colour z.2.2.1.2)

theorem star_mismatch (hv : T.Valid z.1 z.2.2) (h : T.enough z.1) (j : T.L.Pattern a) :
    (T.starRequest j).mismatch (T.showAll z) ≤ T.starCollision j z.1 := by
  have H := group_sample (options_pos hv h j) T.rightSlot
  rw [free_count hv,T.seen_batch a j _ rfl] at H
  exact H

theorem star_formula {x : T.Profile} (h : T.enough x) (j : T.L.Pattern a) :
    (T.starRequest j).Formula (T.starPrice j) (T.starCollision j) x := by
  constructor
  · rintro z rfl hv y
    rw [← options_ratio hv (y,j)]
    exact draw_cap (lists_pos hv h (y,j)) (lists_sub hv _)
  · rintro z rfl hv y p hp
    have hp' := (Law.draw_pos (options_pos hv h j) p).mp hp
    rw [← options_ratio hv (y,j),← options_iff hv j y hp']
    exact draw_ratio (lists_pos hv h (y,j)) hp'
  · rintro z rfl hv
    exact star_mismatch hv h j


end Template
end ThreeSat.Model
