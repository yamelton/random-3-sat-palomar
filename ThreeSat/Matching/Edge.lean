module
public import ThreeSat.Matching.Batch
import all ThreeSat.Matching.Batch
public import ThreeSat.Law.Uniform
import all ThreeSat.Law.Uniform
@[expose] public section


/-! The two descriptions of a uniformly distinguished edge are equal in law. -/

open Finset ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*}

def unitCount (i j : ι) : ℕ := if i = j then 1 else 0

def choices (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β)
    (i : ι) (r : Edges α β) := cell a (freeL s r) i ×ˢ cell b (freeR t r) i

variable {a : α → ι} {b : β → ι} {s : Finset α} {t : Finset β}
    {m : ι → ℕ} {r : Edges α β} {e : α × β} {i : ι}

theorem mem_choices : e ∈ choices a b s t i r ↔
    e ∈ freeL s r ×ˢ freeR t r ∧ a e.1 = i ∧ b e.2 = i := by
  simp only [choices,mem_product,mem_cell]
  tauto

theorem Fills.options (h : Fills a b s t m r) (i : ι) :
    (choices a b s t i r).card = (hist a s i - m i) * (hist b t i - m i) := by
  rw [choices,card_product]
  exact congrArg₂ Nat.mul (congrFun h.free_left i) (congrFun h.free_right i)

theorem Fills.remove (h : Fills a b s t (m + unitCount i) r) (he : e ∈ part a r i) :
    Fills a b s t m (r.erase e) ∧ e ∈ choices a b s t i (r.erase e) := by
  obtain ⟨hr,ha⟩ := mem_part.mp he
  refine ⟨⟨h.toValid.erase e,fun f hf => h.agree f (mem_erase.mp hf).2,?_⟩,
    mem_choices.mpr ⟨h.toValid.removed hr,ha,(h.agree e hr).symm.trans ha⟩⟩
  funext j
  have H := erase_hist (a ∘ Prod.fst) hr j
  rw [Function.comp_apply,ha,h.count,Pi.add_apply,unitCount] at H
  exact Nat.add_right_cancel H

theorem Fills.restore (h : Fills a b s t m r) (he : e ∈ choices a b s t i r) :
    Fills a b s t (m + unitCount i) (insert e r) ∧ e ∈ part a (insert e r) i := by
  obtain ⟨hf,ha,hb⟩ := mem_choices.mp he
  refine ⟨⟨h.toValid.insert hf,?_,?_⟩,mem_part.mpr ⟨mem_insert_self _ _,ha⟩⟩
  · intro f hh
    rcases mem_insert.mp hh with rfl|hr
    · exact ha.trans hb.symm
    · exact h.agree _ hr
  · funext j
    rw [hist_insert _ (fresh hf),Function.comp_apply,ha,h.count]
    rfl

def pointed (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β) (m : ι → ℕ) (i : ι) :=
  ((batch a b s t m) ×ˢ (s ×ˢ t)).filter fun z => z.2 ∈ part a z.1 i

@[simp] theorem mem_pointed {z : Edges α β × (α × β)} :
    z ∈ pointed a b s t m i ↔ Fills a b s t m z.1 ∧ z.2 ∈ part a z.1 i := by
  simp only [pointed,mem_filter,mem_product (s := batch _ _ _ _ _),mem_batch]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,h.1.inside (mem_part.mp h.2).1⟩,h.2⟩⟩

theorem edge_deletion [Fintype ι] [Nonempty α] [Nonempty β]
    (hs : (batch a b s t (m + unitCount i)).Nonempty) :
    (Law.draw (batch a b s t (m + unitCount i))).joint (fun r => Law.draw (part a r i)) =
    (Law.draw (batch a b s t m)).bind (fun r =>
      (Law.draw (choices a b s t i r)).map fun e => (insert e r,e)) := by
  obtain ⟨ha,hb⟩ := exists_batch.mp hs
  have hm (j) : m j ≤ (m + unitCount i) j := Nat.le_add_right _ _
  have hs' : (batch a b s t m).Nonempty := exists_batch.mpr
    ⟨le_trans hm ha,le_trans hm hb⟩
  have hi : (m + unitCount i) i = m i + 1 := by simp [unitCount]
  have h₀ : 0 < (m + unitCount i) i := by rw [hi]; omega
  have ha' : m i < hist a s i := Nat.lt_of_succ_le (hi.symm.trans_le (ha i))
  have hb' : m i < hist b t i := Nat.lt_of_succ_le (hi.symm.trans_le (hb i))
  have h₁ : 0 < (hist a s i - m i)*(hist b t i - m i) :=
    Nat.mul_pos (Nat.sub_pos_of_lt ha') (Nat.sub_pos_of_lt hb')
  trans Law.draw (pointed a b s t (m + unitCount i) i)
  · exact Law.draw_disintegrate (t := fun r => part a r i) hs h₀
      (fun r hr => (mem_batch.mp hr).part_card i) Prod.mk Prod.fst Prod.snd
      (fun r hr e he => mem_pointed.mpr ⟨mem_batch.mp hr,he⟩)
      (fun z hz => ⟨mem_batch.mpr (mem_pointed.mp hz).1,(mem_pointed.mp hz).2⟩)
      (fun _ _ _ _ => ⟨rfl,rfl⟩) (fun _ _ => rfl)
  · symm
    refine Law.draw_disintegrate (t := choices a b s t i) hs' h₁
      (fun r hr => (mem_batch.mp hr).options i) (fun r e => (insert e r,e))
      (fun z => z.1.erase z.2) Prod.snd ?_ ?_ ?_ ?_
    · exact fun _ hr _ he => mem_pointed.mpr ((mem_batch.mp hr).restore he)
    · intro z hz
      obtain ⟨h,he⟩ := mem_pointed.mp hz
      exact ⟨mem_batch.mpr (h.remove he).1,(h.remove he).2⟩
    · intro r hr e he
      simp [fresh (mem_choices.mp he).1]
    · rintro ⟨r,e⟩ h
      have he : e ∈ r := (mem_part.mp (mem_pointed.mp h).2).1
      simp [insert_erase he]

end ThreeSat.Matching
