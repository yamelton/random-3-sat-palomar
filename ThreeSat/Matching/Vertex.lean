module
public import ThreeSat.Matching.Split
import all ThreeSat.Matching.Split
public import ThreeSat.Law.Fibres
import all ThreeSat.Law.Fibres
@[expose] public section


/-! Exact conditional disintegration after removing all sockets at a vertex. -/

open Finset ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*}

def withPattern (a : α → ι) (b : β → ι) (s u : Finset α) (t : Finset β)
    (m : ι → ℕ) (j : Finset α) :=
  (batch a b (s ∪ u) t m).filter fun r => pattern u r = j

def partners (a : α → ι) (b : β → ι) (j : Finset α) (t : Finset β)
    (r : Edges α β) := batch a b j (freeR t r) (hist a j)

def ways [Fintype ι] (o l : ι → ℕ) : ℕ := ∏ i, (o i).descFactorial (l i)

variable {a : α → ι} {b : β → ι} {s u j : Finset α} {t : Finset β}
    {m : ι → ℕ} {r : Edges α β}

@[simp] theorem mem_withPattern :
    r ∈ withPattern a b s u t m j ↔ Fills a b (s ∪ u) t m r ∧ pattern u r = j := by
  rw [withPattern,mem_filter,mem_batch]

theorem subset_of_pattern (hu : (withPattern a b s u t m j).Nonempty) :
    j ⊆ u ∧ hist a j ≤ m := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨hv,rfl⟩ := mem_withPattern.mp hr
  rw [pattern_eq,← hv.hist_left]
  exact ⟨inter_subset_left,hist_mono _ inter_subset_right⟩

variable [Fintype ι]

theorem partners_card (h : Fills a b s t m r) (j : Finset α) :
    (partners a b j t r).card = ways (hist b t - m) (hist a j) := by
  rw [partners,full_card,h.free_right,ways]

theorem regular_cut (hd : Disjoint s u) (hj : j ⊆ u) (hm : hist a j ≤ m) :
    Law.Regular (batch a b s t (m - hist a j)) (partners a b j t)
      (withPattern a b s u t m j) (ways (hist b t - (m - hist a j)) (hist a j))
      (· ∪ ·) (far u) (near u) := by
  constructor
  · exact fun _ hr => partners_card (mem_batch.mp hr) j
  · intro r hr p hp
    have H := mem_batch.mp hr
    have K := mem_batch.mp hp
    have V := H.join K hj hd
    rw [tsub_add_cancel_of_le hm] at V
    apply mem_withPattern.mpr
    refine ⟨V,?_⟩
    rw [pattern,(split_join H.toValid K.toValid hj hd).2]
    exact K.all_left
  · intro r hr
    obtain ⟨h,rfl⟩ := mem_withPattern.mp hr
    exact ⟨mem_batch.mpr h.split.1,mem_batch.mpr h.split.2⟩
  · exact fun _ hr _ hp => split_join (mem_batch.mp hr).toValid (mem_batch.mp hp).toValid hj hd
  · exact fun _ _ => rejoin _ _

theorem vertex_count (hd : Disjoint s u) (hj : j ⊆ u) (hm : hist a j ≤ m) :
    (withPattern a b s u t m j).card =
      (batch a b s t (m - hist a j)).card * ways (hist b t - (m - hist a j)) (hist a j) :=
  (regular_cut hd hj hm).card_eq

theorem vertex_deletion (hd : Disjoint s u) (hu : (withPattern a b s u t m j).Nonempty) :
    ((Law.draw (batch a b (s ∪ u) t m)).fiber (pattern u) j).map
      (fun r => (far u r,near u r)) =
    (Law.draw (batch a b s t (m - hist a j))).joint (fun r => Law.draw (partners a b j t r)) := by
  obtain ⟨hj,hm⟩ := subset_of_pattern hu
  have hs : (batch a b (s ∪ u) t m).Nonempty :=
    hu.mono (filter_subset _ _)
  rw [Law.fiber,Law.draw_condition hs (A := fun r => pattern u r = j) hu]
  exact (regular_cut hd hj hm).joint_eq hu

end ThreeSat.Matching
