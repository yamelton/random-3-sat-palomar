module
public import ThreeSat.Matching.Count
import all ThreeSat.Matching.Count
@[expose] public section


/-! Histograms of colours and their behaviour under forgetting colours. -/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ : Type*}

def cell (a : α → ι) (s : Finset α) (i : ι) := s.filter (fun x => a x = i)
def hist (a : α → ι) (s : Finset α) (i : ι) := (cell a s i).card
def collect [Fintype ι] (f : ι → κ) (m : ι → ℕ) (k : κ) :=
  ∑ i : ι with f i = k, m i

variable {a : α → ι} {b : β → ι} {s s' u : Finset α} {i : ι} {x : α}

@[simp] theorem mem_cell : x ∈ cell a s i ↔ x ∈ s ∧ a x = i := mem_filter
theorem cell_sub (a : α → ι) (s : Finset α) (i : ι) : cell a s i ⊆ s := filter_subset _ _

theorem hist_mono (a : α → ι) (hs : s ⊆ s') : hist a s ≤ hist a s' :=
  fun _ => card_le_card fun _ h => mem_cell.mpr ⟨hs (mem_cell.mp h).1,(mem_cell.mp h).2⟩

theorem cell_sdiff [DecidableEq α] (a : α → ι) (s u : Finset α) (i : ι) :
    cell a (s \ u) i = cell a s i \ cell a u i := by
  ext
  simp only [mem_sdiff,mem_cell]
  tauto

theorem hist_sdiff [DecidableEq α] (a : α → ι) (h : u ⊆ s) : hist a (s \ u) = hist a s - hist a u := by
  funext i
  rw [hist,cell_sdiff,card_sdiff_of_subset]
  · rfl
  · intro x hx
    exact mem_cell.mpr ⟨h (mem_cell.mp hx).1,(mem_cell.mp hx).2⟩

theorem hist_union [DecidableEq α] (a : α → ι) (h : Disjoint s u) : hist a (s ∪ u) = hist a s + hist a u := by
  funext i
  have hd := h.mono (cell_sub a s i) (cell_sub a u i)
  unfold cell at hd
  change (#((s ∪ u).filter _)) = _
  rw [filter_union,card_union_of_disjoint hd]
  rfl

theorem hist_insert [DecidableEq α] (a : α → ι) (hx : x ∉ s) (i : ι) :
    hist a (insert x s) i = hist a s i + if a x = i then 1 else 0 := by
  rw [hist,cell,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
    rfl
  · simp [hist,cell]

theorem hist_congr {a' : α → ι} (h : ∀ x ∈ s, a x = a' x) : hist a s = hist a' s := by
  funext i
  exact congrArg Finset.card (filter_congr fun x hx => by rw [h x hx])

theorem hist_image [DecidableEq α] (a : α → ι) {t : Finset β} {f : β → α} (hf : Set.InjOn f t) :
    hist a (t.image f) = hist (a ∘ f) t := by
  funext i
  have he : cell a (t.image f) i = (cell (a ∘ f) t i).image f := by
    ext x
    simp only [mem_cell,mem_image,Function.comp_apply]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨hy,he⟩,rfl⟩
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,he⟩
  rw [hist,he,card_image_of_injOn (hf.mono (cell_sub _ _ _))]
  rfl

theorem total_hist [Fintype ι] (a : α → ι) (s : Finset α) : ∑ i, hist a s i = s.card := by
  simpa using! sum_card_fiberwise_eq_card_filter s univ a

theorem collect_hist [Fintype ι] (f : ι → κ) (a : α → ι) (s : Finset α) :
    collect f (hist a s) = hist (f ∘ a) s := by
  funext k
  simpa [Function.comp_def] using! sum_card_fiberwise_eq_card_filter s (univ.filter (fun i => f i = k)) a

theorem erase_hist [DecidableEq α] (a : α → ι) (hx : x ∈ s) (i : ι) :
    hist a (s.erase x) i + (if a x = i then 1 else 0) = hist a s i := by
  rw [← hist_insert _ (notMem_erase x s),insert_erase hx]

end ThreeSat.Matching
