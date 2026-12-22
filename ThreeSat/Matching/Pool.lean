module
public import ThreeSat.Law.Basic
import all ThreeSat.Law.Basic
@[expose] public section


/-!
A partial bipartite matching is a finite set of pairs with injective
projections. Both ambient types may be infinite. We work first with a
single pool and both endpoint sets fixed.
-/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β : Type*}

abbrev Edges (α β : Type*) := Finset (α × β)

def left (r : Edges α β) := r.image Prod.fst
def right (r : Edges α β) := r.image Prod.snd
def freeL (s : Finset α) (r : Edges α β) := s \ left r
def freeR (t : Finset β) (r : Edges α β) := t \ right r

structure Valid (s : Finset α) (t : Finset β) (r : Edges α β) : Prop where
  inside : r ⊆ s ×ˢ t
  first : Set.InjOn Prod.fst (r : Set (α × β))
  second : Set.InjOn Prod.snd (r : Set (α × β))

def pool (s : Finset α) (t : Finset β) (m : ℕ) :=
  (s ×ˢ t).powerset.filter fun r => Valid s t r ∧ r.card = m

def size (s : Finset α) (t : Finset β) (m : ℕ) := (pool s t m).card

variable {s : Finset α} {t : Finset β} {r r' : Edges α β} {m : ℕ} {e : α × β}

@[simp] theorem mem_pool : r ∈ pool s t m ↔ Valid s t r ∧ r.card = m := by
  rw [pool,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨h.1.inside,h⟩⟩

theorem empty_valid (s : Finset α) (t : Finset β) : Valid s t ∅ :=
  ⟨empty_subset _,by simp,by simp⟩

theorem size_zero (s : Finset α) (t : Finset β) : size s t 0 = 1 := by
  have he : pool s t 0 = {∅} := by
    ext x
    simp only [mem_pool,card_eq_zero,mem_singleton]
    exact ⟨fun h => h.2,fun h => h.symm ▸ ⟨empty_valid _ _,rfl⟩⟩
  rw [size,he,card_singleton]

theorem in_left (h : e ∈ r) : e.1 ∈ left r := mem_image_of_mem _ h
theorem in_right (h : e ∈ r) : e.2 ∈ right r := mem_image_of_mem _ h

theorem left_some {x : α} : x ∈ left r ↔ ∃ y, (x,y) ∈ r := by
  rw [left,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨b,h⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,rfl⟩

theorem right_some {y : β} : y ∈ right r ↔ ∃ x, (x,y) ∈ r := by
  rw [right,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨a,h⟩
  · rintro ⟨x,h⟩
    exact ⟨_,h,rfl⟩

theorem Valid.subset (h : Valid s t r) (hr : r' ⊆ r) : Valid s t r' :=
  ⟨hr.trans h.inside,h.first.mono hr,h.second.mono hr⟩

theorem Valid.left_subset (h : Valid s t r) : left r ⊆ s := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (mem_product.mp (h.inside he)).1

theorem Valid.right_subset (h : Valid s t r) : right r ⊆ t := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (mem_product.mp (h.inside he)).2

theorem Valid.left_card (h : Valid s t r) : (left r).card = r.card := card_image_of_injOn h.first
theorem Valid.right_card (h : Valid s t r) : (right r).card = r.card := card_image_of_injOn h.second

theorem Valid.freeL_card (h : Valid s t r) : (freeL s r).card = s.card - r.card := by
  rw [freeL,card_sdiff_of_subset h.left_subset,h.left_card]
theorem Valid.freeR_card (h : Valid s t r) : (freeR t r).card = t.card - r.card := by
  rw [freeR,card_sdiff_of_subset h.right_subset,h.right_card]

theorem Valid.erase (h : Valid s t r) (e : α × β) : Valid s t (r.erase e) :=
  h.subset (erase_subset _ _)

theorem Valid.removed (h : Valid s t r) (he : e ∈ r) :
    e ∈ freeL s (r.erase e) ×ˢ freeR t (r.erase e) := by
  obtain ⟨ha,hb⟩ := mem_product.mp (h.inside he)
  refine mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,?_⟩,mem_sdiff.mpr ⟨hb,?_⟩⟩
  · intro hn
    obtain ⟨z,hz,hze⟩ := mem_image.mp hn
    obtain ⟨hne,hzr⟩ := mem_erase.mp hz
    exact hne (h.first hzr he hze)
  · intro hn
    obtain ⟨z,hz,hze⟩ := mem_image.mp hn
    obtain ⟨hne,hzr⟩ := mem_erase.mp hz
    exact hne (h.second hzr he hze)

theorem fresh (he : e ∈ freeL s r ×ˢ freeR t r) : e ∉ r :=
  fun h => (mem_sdiff.mp (mem_product.mp he).1).2 (in_left h)

theorem Valid.insert (h : Valid s t r) (he : e ∈ freeL s r ×ˢ freeR t r) :
    Valid s t (Insert.insert e r) := by
  obtain ⟨ha,hb⟩ := mem_product.mp he
  obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
  obtain ⟨ht,hm⟩ := mem_sdiff.mp hb
  refine ⟨insert_subset (mem_product.mpr ⟨hs,ht⟩) h.inside,?_,?_⟩
  · intro f hf g hg heq
    replace hf := mem_insert.mp hf
    replace hg := mem_insert.mp hg
    rcases hf with hf|hf <;> rcases hg with hg|hg
    · exact hf.trans hg.symm
    · subst f
      exact False.elim (hn (heq.symm ▸ in_left hg))
    · subst g
      exact False.elim (hn (heq ▸ in_left hf))
    · exact h.first hf hg heq
  · intro f hf g hg heq
    replace hf := mem_insert.mp hf
    replace hg := mem_insert.mp hg
    rcases hf with hf|hf <;> rcases hg with hg|hg
    · exact hf.trans hg.symm
    · subst f
      exact False.elim (hm (heq.symm ▸ in_right hg))
    · subst g
      exact False.elim (hm (heq ▸ in_right hf))
    · exact h.second hf hg heq

end ThreeSat.Matching
