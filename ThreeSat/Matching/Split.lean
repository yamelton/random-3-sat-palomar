module
public import ThreeSat.Matching.Batch
import all ThreeSat.Matching.Batch
@[expose] public section


/-!
Cutting a batch at an arbitrary set of left sockets. Matched sockets on
the cut are the domain of a full injection into the remaining free pool.
-/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*}

def far (u : Finset α) (r : Edges α β) := r.filter (fun e => e.1 ∉ u)
def near (u : Finset α) (r : Edges α β) := r.filter (fun e => e.1 ∈ u)
def pattern (u : Finset α) (r : Edges α β) := left (near u r)

variable {a : α → ι} {b : β → ι} {s u j : Finset α} {t : Finset β}
    {m k : ι → ℕ} {r p : Edges α β} {e : α × β}

@[simp] theorem mem_near : e ∈ near u r ↔ e ∈ r ∧ e.1 ∈ u := mem_filter
@[simp] theorem mem_far : e ∈ far u r ↔ e ∈ r ∧ e.1 ∉ u := mem_filter

theorem pattern_eq (u : Finset α) (r : Edges α β) : pattern u r = u ∩ left r := by
  ext x
  simp only [pattern,mem_inter,left_some,mem_near]
  exact ⟨fun ⟨y,h,hu⟩ => ⟨hu,y,h⟩,fun ⟨hu,y,h⟩ => ⟨y,h,hu⟩⟩

theorem parts_disjoint (u : Finset α) (r : Edges α β) : Disjoint (far u r) (near u r) :=
  disjoint_left.mpr fun _ h h' => (mem_far.mp h).2 (mem_near.mp h').2

theorem rejoin (u : Finset α) (r : Edges α β) : far u r ∪ near u r = r := by
  ext
  simp only [mem_union,mem_far,mem_near]
  tauto

theorem Fills.all_left [Fintype ι] (h : Fills a b s t (hist a s) r) : left r = s :=
  eq_of_subset_of_card_le h.left_subset (by
    have H := h.hist_left
    rw [← total_hist a s,← total_hist a (left r),H])

theorem Fills.join (h : Fills a b s t m r) (h' : Fills a b j (freeR t r) k p)
    (hj : j ⊆ u) (hd : Disjoint s u) : Fills a b (s ∪ u) t (m + k) (r ∪ p) := by
  have ds := hd.mono_right hj
  have dj (e : α × β) (he : e ∈ p) := mem_product.mp (h'.inside he)
  have dn (e : α × β) (he : e ∈ r) := mem_product.mp (h.inside he)
  have df (e f : α × β) (he : e ∈ r) (hf : f ∈ p) : e.1 ≠ f.1 :=
    fun h => disjoint_left.mp ds (dn e he).1 (h.symm ▸ (dj f hf).1)
  have dg (e f : α × β) (he : e ∈ r) (hf : f ∈ p) : e.2 ≠ f.2 :=
    fun h => (mem_sdiff.mp (dj f hf).2).2 (h ▸ in_right he)
  have dr : Disjoint r p := disjoint_left.mpr fun e he hf => df e e he hf rfl
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · exact mem_product.mpr ⟨mem_union_left _ (dn e he).1,(dn e he).2⟩
    · exact mem_product.mpr ⟨mem_union_right _ (hj (dj e he).1),(mem_sdiff.mp (dj e he).2).1⟩
  · intro e he f hf eq
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact h.first he hf eq
    · exact (df _ _ he hf eq).elim
    · exact (df _ _ hf he eq.symm).elim
    · exact h'.first he hf eq
  · intro e he f hf eq
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact h.second he hf eq
    · exact (dg _ _ he hf eq).elim
    · exact (dg _ _ hf he eq.symm).elim
    · exact h'.second he hf eq
  · exact fun _ he => (mem_union.mp he).elim (h.agree _) (h'.agree _)
  · rw [hist_union _ dr,h.count,h'.count]

theorem Fills.split (h : Fills a b (s ∪ u) t m r) :
    Fills a b s t (m - hist a (pattern u r)) (far u r) ∧
    Fills a b (pattern u r) (freeR t (far u r)) (hist a (pattern u r)) (near u r) := by
  have hf := h.toValid.subset (filter_subset (fun e => e.1 ∉ u) r)
  have hn := h.toValid.subset (filter_subset (fun e => e.1 ∈ u) r)
  have hc : hist (a ∘ Prod.fst) (near u r) = hist a (pattern u r) :=
    (hist_image a hn.first).symm
  refine ⟨⟨⟨?_,hf.first,hf.second⟩,fun e he => h.agree e (mem_far.mp he).1,?_⟩,
    ⟨⟨?_,hn.first,hn.second⟩,fun e he => h.agree e (mem_near.mp he).1,hc⟩⟩
  · intro e he
    obtain ⟨he₁,he₂⟩ := mem_product.mp (hf.inside he)
    exact mem_product.mpr ⟨(mem_union.mp he₁).resolve_right (mem_far.mp he).2,he₂⟩
  · have H := hist_union (a ∘ Prod.fst) (parts_disjoint u r)
    rw [rejoin,h.count,hc] at H
    rw [H,add_tsub_cancel_right]
  · intro e he
    refine mem_product.mpr ⟨in_left he,mem_sdiff.mpr ⟨(mem_product.mp (hn.inside he)).2,?_⟩⟩
    intro hs
    obtain ⟨f,hf,heq⟩ := mem_image.mp hs
    have heq' := h.second (mem_far.mp hf).1 (mem_near.mp he).1 heq
    exact disjoint_left.mp (parts_disjoint u r) (heq' ▸ hf) he

theorem split_join (h : Valid s t r) (h' : Valid j (freeR t r) p) (hj : j ⊆ u)
    (hd : Disjoint s u) : far u (r ∪ p) = r ∧ near u (r ∪ p) = p := by
  have h₀ (e : α × β) (he : e ∈ r) : e.1 ∉ u :=
    disjoint_left.mp hd (mem_product.mp (h.inside he)).1
  have h₁ (e : α × β) (he : e ∈ p) : e.1 ∈ u :=
    hj (mem_product.mp (h'.inside he)).1
  constructor
  · ext e
    rw [mem_far,mem_union]
    exact ⟨fun he => he.1.resolve_right (mt (h₁ _) he.2),fun he => ⟨.inl he,h₀ _ he⟩⟩
  · ext e
    rw [mem_near,mem_union]
    exact ⟨fun he => he.1.resolve_left (fun hm => h₀ _ hm he.2),fun he => ⟨.inr he,h₁ _ he⟩⟩

end ThreeSat.Matching
