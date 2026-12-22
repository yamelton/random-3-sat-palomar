module
public import ThreeSat.Matching.Bins
import all ThreeSat.Matching.Bins
@[expose] public section


/-! A matching at specified counts for each type and colour. -/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ : Type*}

def part (a : α → ι) (r : Edges α β) := cell (a ∘ Prod.fst) r

structure Fills (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β)
    (m : ι → ℕ) (r : Edges α β) : Prop extends Valid s t r where
  agree : ∀ e ∈ r, a e.1 = b e.2
  count : hist (a ∘ Prod.fst) r = m

def batch (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β) (m : ι → ℕ) :=
  (s ×ˢ t).powerset.filter (Fills a b s t m)

variable {a : α → ι} {b : β → ι} {s : Finset α} {t : Finset β}
    {m : ι → ℕ} {r : Edges α β} {e : α × β} {i : ι}

@[simp] theorem mem_part : e ∈ part a r i ↔ e ∈ r ∧ a e.1 = i := mem_cell
@[simp] theorem mem_batch : r ∈ batch a b s t m ↔ Fills a b s t m r := by
  rw [batch,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨h.inside,h⟩⟩

namespace Fills
variable (h : Fills a b s t m r)
include h

theorem hist_left : hist a (left r) = m := (hist_image a h.first).trans h.count
theorem hist_right : hist b (right r) = m :=
  (hist_image b h.second).trans ((hist_congr fun e he => (h.agree e he).symm).trans h.count)

theorem free_left : hist a (freeL s r) = hist a s - m := by
  rw [freeL,hist_sdiff _ h.left_subset,h.hist_left]
theorem free_right : hist b (freeR t r) = hist b t - m := by
  rw [freeR,hist_sdiff _ h.right_subset,h.hist_right]

theorem feasible : m ≤ hist a s ∧ m ≤ hist b t :=
  ⟨h.hist_left ▸ hist_mono a h.left_subset,h.hist_right ▸ hist_mono b h.right_subset⟩

theorem forget [Fintype ι] (f : ι → κ) :
    Fills (f ∘ a) (f ∘ b) s t (collect f m) r := by
  refine ⟨h.toValid,fun e he => congrArg f (h.agree e he),?_⟩
  rw [← h.count,collect_hist]
  rfl

theorem part_card (i : ι) : (part a r i).card = m i := congrFun h.count i

theorem by_pool (i : ι) :
    part a r i ∈ pool (cell a s i) (cell b t i) (m i) := by
  have hh := h.toValid.subset (cell_sub (a ∘ Prod.fst) r i)
  refine mem_pool.mpr ⟨⟨?_,hh.first,hh.second⟩,h.part_card i⟩
  intro e he
  obtain ⟨hr,ha⟩ := mem_part.mp he
  obtain ⟨hs,ht⟩ := mem_product.mp (h.inside hr)
  exact mem_product.mpr ⟨mem_cell.mpr ⟨hs,ha⟩,mem_cell.mpr ⟨ht,(h.agree e hr).symm.trans ha⟩⟩

end Fills

theorem fills_of_pool (h : ∀ i, part a r i ∈ pool (cell a s i) (cell b t i) (m i)) :
    Fills a b s t m r := by
  have V (e : α × β) (he : e ∈ r) := mem_product.mp
    ((mem_pool.mp (h (a e.1))).1.inside (mem_part.mpr ⟨he,rfl⟩))
  have agree (e : α × β) (he : e ∈ r) : a e.1 = b e.2 :=
    (mem_cell.mp (V e he).2).2.symm
  refine ⟨⟨?_,?_,?_⟩,agree,funext (fun i => (mem_pool.mp (h i)).2)⟩
  · intro e he
    exact mem_product.mpr ⟨(mem_cell.mp (V e he).1).1,(mem_cell.mp (V e he).2).1⟩
  · intro e he f hf eq
    exact (mem_pool.mp (h (a e.1))).1.first (mem_part.mpr ⟨he,rfl⟩)
      (mem_part.mpr ⟨hf,congrArg a eq.symm⟩) eq
  · intro e he f hf eq
    exact (mem_pool.mp (h (b e.2))).1.second (mem_part.mpr ⟨he,agree e he⟩)
      (mem_part.mpr ⟨hf,(agree f hf).trans (congrArg b eq.symm)⟩) eq

variable [Fintype ι]

def merge (p : ι → Edges α β) := univ.biUnion p

theorem merge_part (a : α → ι) (r : Edges α β) : merge (part a r) = r := by
  ext e
  simp [merge]

theorem part_merge {p : ι → Edges α β}
    (h : ∀ i, p i ∈ pool (cell a s i) (cell b t i) (m i)) :
    part a (merge p) = p := by
  funext i
  ext e
  rw [mem_part,merge,mem_biUnion]
  have V (j : ι) (he : e ∈ p j) : a e.1 = j :=
    (mem_cell.mp (mem_product.mp ((mem_pool.mp (h j)).1.inside he)).1).2
  constructor
  · rintro ⟨⟨j,_,hj⟩,he⟩
    rwa [← he,V j hj]
  · intro he
    exact ⟨⟨_,mem_univ _,he⟩,V _ he⟩

theorem batch_card (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β) (m : ι → ℕ) :
    (batch a b s t m).card = ∏ i, size (cell a s i) (cell b t i) (m i) := by
  let T (i : ι) := pool (cell a s i) (cell b t i) (m i)
  change _ = ∏ i, (T i).card
  rw [← Fintype.card_piFinset]
  refine card_nbij' (part a) merge ?_ ?_ (fun _ _ => merge_part _ _) ?_
  · intro r hr
    exact Fintype.mem_piFinset.mpr (mem_batch.mp hr).by_pool
  · intro p hp
    have H := Fintype.mem_piFinset.mp hp
    apply mem_batch.mpr
    apply fills_of_pool
    rw [part_merge (a := a) (b := b) (s := s) (t := t) (m := m) H]
    exact H
  · intro p hp
    exact part_merge (a := a) (b := b) (s := s) (t := t) (m := m) (Fintype.mem_piFinset.mp hp)

theorem exists_batch : (batch a b s t m).Nonempty ↔ m ≤ hist a s ∧ m ≤ hist b t := by
  constructor
  · rintro ⟨r,hr⟩
    exact (mem_batch.mp hr).feasible
  · rintro ⟨ha,hb⟩
    rw [← card_pos,batch_card]
    exact Finset.prod_pos fun i _ => (size_pos _ _ _).mpr ⟨ha i,hb i⟩

theorem full_card [Fintype κ] (a : α → κ) (b : β → κ) (s : Finset α) (t : Finset β) :
    (batch a b s t (hist a s)).card =
      ∏ i, (hist b t i).descFactorial (hist a s i) := by
  rw [batch_card]
  exact prod_congr rfl fun _ _ => size_full _ _

end ThreeSat.Matching
