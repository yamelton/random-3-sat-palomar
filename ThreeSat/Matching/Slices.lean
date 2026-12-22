module
public import ThreeSat.Matching.Permutation
import all ThreeSat.Matching.Permutation
public import ThreeSat.Law.Slice
import all ThreeSat.Law.Slice
@[expose] public section


/-! Disintegrations grouped as weighted kernels, ready to compose. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ : Type*} {a a₀ : α → ι} {b b₀ : β → ι} {s u j : Finset α}
    {t : Finset β} {m : ι → ℕ} {f : ι → κ} {i : ι}

theorem agrees_on {r : Edges α β} (h : Fills a b s t m r)
    (ha : ∀ x ∈ s, a x = a₀ x) (hb : ∀ y ∈ t, b y = b₀ y) : Fills a₀ b₀ s t m r := by
  refine ⟨h.toValid,?_,?_⟩
  · intro e he
    obtain ⟨hs,ht⟩ := mem_product.mp (h.inside he)
    rw [← ha _ hs,← hb _ ht,h.agree e he]
  · rw [← h.count]
    exact hist_congr fun _ he => (ha _ (mem_product.mp (h.inside he)).1).symm

theorem batch_congr (ha : ∀ x ∈ s, a x = a₀ x) (hb : ∀ y ∈ t, b y = b₀ y) (m : ι → ℕ) :
    batch a b s t m = batch a₀ b₀ s t m := by
  ext r
  rw [mem_batch,mem_batch]
  exact ⟨fun h => agrees_on h ha hb,
    fun h => agrees_on h (fun _ hx => (ha _ hx).symm) (fun _ hy => (hb _ hy).symm)⟩

variable [Fintype ι]

theorem cut_slice (hs : (batch a b (s ∪ u) t m).Nonempty) (hd : Disjoint s u)
    (hj : j ⊆ u) (hm : hist a j ≤ m) :
    (Law.draw (batch a b (s ∪ u) t m)).Slice (fun r => pattern u r = j)
      (fun r => (far u r,near u r)) (chance (hist a (s ∪ u)) m (hist a u) (hist a j))
      ((Law.draw (batch a b s t (m - hist a j))).joint (fun r => Law.draw (partners a b j t r))) := by
  have he := pattern_probability hs hd hj hm
  by_cases hu : (withPattern a b s u t m j).Nonempty
  · exact Law.slice_fiber he (vertex_deletion hd hu)
  have hn (r) (hr : 0 < (Law.draw (batch a b (s ∪ u) t m)).atom r) (h : pattern u r = j) :
      False := hu ⟨r,mem_filter.mpr ⟨(Law.draw_pos hs _).mp hr,h⟩⟩
  have H := Law.slice_none (Law.draw (batch a b (s ∪ u) t m)) (fun r => pattern u r = j)
    (fun r => (far u r,near u r)) ((Law.draw (batch a b s t (m - hist a j))).joint
      (fun r => Law.draw (partners a b j t r))) hn
  rw [← he,Law.map_atom,H.prob]
  exact H

theorem label_slice [Nonempty ι] [Fintype κ] {c : α → κ} {v : α}
    (hs : hist c s = collect f m) (hv : v ∉ s) (hi : f i = c v) :
    (Law.draw (labels c f (insert v s) (m + unitCount i))).Slice (fun x => x v = i)
      (setAt v (Classical.arbitrary ι)) ((m i + 1:ℝ) / (hist c s (c v) + 1:ℝ))
      (Law.draw (labels c f s m)) :=
  Law.slice_fiber (label_probability hs hv hi) (label_deletion hs hv hi)

omit [Fintype ι] in
theorem part_public {r : Edges α β} (i : ι) (f : ι → κ) :
    (part (f ∘ a) r (f i)).filter (fun e => a e.1 = i) = part a r i := by
  ext e
  simp only [mem_filter,mem_part,Function.comp_apply]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,congrArg _ h.2⟩,h.2⟩⟩

omit [Fintype ι] in
theorem part_pos {r : Edges α β} (h : Fills a b s t (m + unitCount i) r) :
    (part a r i).Nonempty := by
  rw [← card_pos,h.part_card]
  simp [unitCount]

theorem mark_slice [Nonempty α] [Nonempty β] {r : Edges α β}
    (h : Fills a b s t (m + unitCount i) r) (f : ι → κ) :
    (Law.draw (part (f ∘ a) r (f i))).Slice (fun e => a e.1 = i) id
      (((m + unitCount i) i:ℝ)/(collect f (m + unitCount i) (f i))) (Law.draw (part a r i)) := by
  have hu := part_pos h
  have hp : (part (f ∘ a) r (f i)).Nonempty :=
    hu.mono fun e he => mem_part.mpr ⟨(mem_part.mp he).1,congrArg f (mem_part.mp he).2⟩
  have he : ((part (f ∘ a) r (f i)).filter (fun e => a e.1 = i)).Nonempty := by
    rwa [part_public]
  apply Law.slice_given
  · rw [Law.draw_mass hp,part_public,h.part_card,(h.forget f).part_card]
  · rw [Law.map_id,Law.draw_condition hp he,part_public]

theorem edge_slice [Nonempty α] [Nonempty β]
    (hs : (batch a b s t (m + unitCount i)).Nonempty) (f : ι → κ) :
    ((Law.draw (batch a b s t (m + unitCount i))).joint
      (fun r => Law.draw (part (f ∘ a) r (f i)))).Slice (fun z => a z.2.1 = i)
      (fun z => (z.1.erase z.2,z.2)) (((m + unitCount i) i:ℝ)/(collect f (m + unitCount i) (f i)))
      ((Law.draw (batch a b s t m)).joint (fun r => Law.draw (choices a b s t i r))) := by
  intro k
  have H := edge_deletion hs
  have H' := congrArg (fun Q => Law.E Q (fun z => k (z.1.erase z.2,z.2))) H
  dsimp only at H'
  rw [Law.E_joint,Law.E_bind] at H'
  have hg (r : Edges α β) (hr : 0 < (Law.draw (batch a b s t m)).atom r) :
      (Law.draw (choices a b s t i r)).E (fun e => k ((insert e r).erase e,e)) =
      (Law.draw (choices a b s t i r)).E (fun e => k (r,e)) := by
    obtain ⟨ha,hb⟩ := exists_batch.mp hs
    have Hm (j) : m j ≤ (m + unitCount i) j := Nat.le_add_right _ _
    have hv : (batch a b s t m).Nonempty := exists_batch.mpr ⟨le_trans Hm ha,le_trans Hm hb⟩
    have hh := mem_batch.mp ((Law.draw_pos hv _).mp hr)
    have h₁ : m i < hist a s i := by simpa [unitCount,Nat.succ_le_iff] using ha i
    have h₂ : m i < hist b t i := by simpa [unitCount,Nat.succ_le_iff] using hb i
    have hc : (choices a b s t i r).Nonempty := card_pos.mp (by
      rw [hh.options]
      exact Nat.mul_pos (Nat.sub_pos_of_lt h₁) (Nat.sub_pos_of_lt h₂))
    apply Law.E_congr_pos
    intro e he
    simp [fresh (mem_choices.mp ((Law.draw_pos hc _).mp he)).1]
  rw [Law.E_joint,Law.E_joint,← Law.E_congr_pos _ hg]
  simp only [Law.E_map] at H'
  rw [← H',← Law.E_scale]
  apply Law.E_congr_pos
  intro r hr
  exact mark_slice (mem_batch.mp ((Law.draw_pos hs _).mp hr)) f (fun e => k (r.erase e,e))

end ThreeSat.Matching
