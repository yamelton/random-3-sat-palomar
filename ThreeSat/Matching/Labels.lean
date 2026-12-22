module
public import ThreeSat.Matching.Sampling
import all ThreeSat.Matching.Sampling
@[expose] public section


/-!
Assign hidden labels uniformly to a finite set of vertices. Labels may
only be assigned to their public classes. We count the labelings by
matching each vertex to one of the distinguishable tokens for its label.
-/

open Finset ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α ι κ : Type*}

def bank [Fintype ι] (m : ι → ℕ) :=
  univ.biUnion fun i => ({i} : Finset ι) ×ˢ range (m i)

theorem mem_bank [Fintype ι] {m : ι → ℕ} {p : ι × ℕ} :
    p ∈ bank m ↔ p.2 < m p.1 := by
  cases p
  simp [bank]

theorem hist_bank [Fintype ι] (m : ι → ℕ) : hist Prod.fst (bank m) = m := by
  funext i
  have he : cell Prod.fst (bank m) i = ({i} : Finset ι) ×ˢ range (m i) := by
    ext x
    simp only [mem_cell,mem_bank,mem_product,mem_singleton,mem_range]
    exact ⟨fun h => ⟨h.2,h.2 ▸ h.1⟩,fun h => ⟨h.1.symm ▸ h.2,h.1⟩⟩
  rw [hist,he,card_product,card_singleton,one_mul,card_range]

variable [Nonempty ι]

def pad (s : Finset α) (x : s → ι) (i : α) : ι :=
  if h : i ∈ s then x ⟨i,h⟩ else Classical.arbitrary _

structure Placed (a : α → κ) (f : ι → κ) (s : Finset α) (m : ι → ℕ) (x : α → ι) : Prop where
  allowed : ∀ i ∈ s, f (x i) = a i
  count : hist x s = m
  outside : ∀ i ∉ s, x i = Classical.arbitrary ι

def labels [Fintype ι] (a : α → κ) (f : ι → κ) (s : Finset α) (m : ι → ℕ) :=
  (univ.image (pad (ι := ι) s)).filter (Placed a f s m)

variable {a : α → κ} {f : ι → κ} {s : Finset α} {m : ι → ℕ}
    {x : α → ι} {p : Edges α (ι × ℕ)}

theorem Placed.coarse [Fintype ι] (h : Placed a f s m x) : hist a s = collect f m := by
  rw [← h.count,collect_hist]
  exact hist_congr fun _ hi => (h.allowed _ hi).symm

@[simp] theorem mem_labels [Fintype ι] : x ∈ labels a f s m ↔ Placed a f s m x := by
  rw [labels,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_image.mpr ⟨fun i => x i.val,mem_univ _,?_⟩,h⟩⟩
  funext i
  by_cases hi : i ∈ s
  · simp [pad,hi]
  · simp [pad,hi,h.outside i hi]

def paint (s : Finset α) (p : Edges α (ι × ℕ)) (i : α) : ι :=
  if i ∈ s then (mate p i).1 else Classical.arbitrary _

theorem token_colour {t : Finset (ι × ℕ)} (h : Valid s t p) (e : α × (ι × ℕ)) (he : e ∈ p) :
    paint s p e.1 = e.2.1 := by
  have hu := (mem_product.mp (h.inside he)).1
  rw [paint,if_pos hu,mate_eq h he]

variable [Fintype ι] [Fintype κ]

def allocations (a : α → κ) (f : ι → κ) (s : Finset α) (m : ι → ℕ) :=
  batch a (f ∘ Prod.fst) s (bank m) (hist a s)

theorem paint_placed (h : hist a s = collect f m) (hp : p ∈ allocations a f s m) :
    Placed a f s m (paint s p) := by
  have V := mem_batch.mp hp
  have hr : right p = bank m := by
    apply eq_of_subset_of_card_le V.right_subset
    rw [← total_hist (f ∘ Prod.fst) (bank m),← total_hist (f ∘ Prod.fst) (right p),
      V.hist_right,← collect_hist,hist_bank,h]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hu := mate_in (r := p) (x := i) (by rw [V.all_left]; exact hi)
    rw [paint,if_pos hi]
    exact (V.agree _ hu).symm
  · have H : hist (paint s p) (left p) = hist Prod.fst (right p) := by
      letI : DecidableEq (ι × ℕ) := fun x y => Classical.propDecidable (x = y)
      rw [left,right,hist_image _ V.first,hist_image _ V.second]
      exact hist_congr (token_colour V.toValid)
    rwa [V.all_left,hr,hist_bank] at H
  · exact fun i hi => if_neg hi

theorem paint_fibre (h : Placed a f s m x) :
    (allocations a f s m).filter (fun p => paint s p = x) =
    batch x Prod.fst s (bank m) m := by
  ext p
  rw [mem_filter,mem_batch]
  constructor
  · rintro ⟨hp,rfl⟩
    have H := mem_batch.mp hp
    refine ⟨H.toValid,token_colour H.toValid,?_⟩
    rw [← hist_image _ H.first]
    change hist _ (left p) = _
    rw [H.all_left,h.count]
  · intro hp
    have hl : left p = s := by
      apply eq_of_subset_of_card_le hp.left_subset
      rw [← total_hist x (left p),← total_hist x s,hp.hist_left,h.count]
    refine ⟨mem_batch.mpr ⟨hp.toValid,?_,rfl_of_histo hp hl⟩,?_⟩
    · intro e he
      exact (h.allowed _ (mem_product.mp (hp.inside he)).1).symm.trans
        (congrArg f (hp.agree e he))
    · funext i
      by_cases hi : i ∈ s
      · have he := mate_in (r := p) (x := i) (by rw [hl]; exact hi)
        exact (token_colour hp.toValid _ he).trans (hp.agree _ he).symm
      · simp [paint,hi,h.outside _ hi]
where
  rfl_of_histo {p : Edges α (ι × ℕ)} (hp : Fills x Prod.fst s (bank m) m p)
      (hl : left p = s) : hist (a ∘ Prod.fst) p = hist a s := by
    rw [← hist_image _ hp.first]
    exact congrArg (hist a) hl

end ThreeSat.Matching
