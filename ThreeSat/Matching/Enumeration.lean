module
public import ThreeSat.Matching.Permutation
import all ThreeSat.Matching.Permutation
@[expose] public section


/-!
Forgetting colours costs at most the log of the alphabet size per socket.
This uniform bound controls the start of the scale interpolation.
-/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : α → ι} {b : β → ι} {s : Finset α} {t : Finset β} {m : ι → ℕ}

omit [Fintype κ] in
theorem labels_le [Nonempty ι] (g : α → κ) (f : ι → κ) (s : Finset α) (m : ι → ℕ) :
    (labels g f s m).card ≤ (Fintype.card ι)^s.card := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe]

theorem fact_bounds [Nonempty ι] (f : ι → κ) (m : ι → ℕ) :
    fact m ≤ fact (collect f m) ∧
    fact (collect f m) ≤ (Fintype.card ι)^(∑ i, m i) * fact m := by
  have H : hist (f ∘ Prod.fst) (bank m) = collect f m := by
    rw [← collect_hist,hist_bank]
  have hc := labels_count H
  rw [H] at hc
  rw [← hc]
  have he : (bank m).card = ∑ i, m i := by
    rw [← total_hist Prod.fst (bank m),hist_bank]
  exact ⟨Nat.le_mul_of_pos_left _ (labels_exist.mpr H).card_pos,
    Nat.mul_le_mul_right _ (he ▸ labels_le _ _ _ _)⟩

omit [Fintype κ] in
theorem denom (h : (batch a b s t m).Nonempty) :
    (batch a b s t m).card * (fact m * fact (hist a s - m) * fact (hist b t - m)) =
    fact (hist a s) * fact (hist b t) := by
  obtain ⟨ha,hb⟩ := exists_batch.mp h
  rw [← ways_fact ha,← ways_fact hb,← mul_assoc,← mul_assoc,batch_count]
  ring

omit [Fintype κ] in
theorem collect_sub (f : ι → κ) {m n : ι → ℕ} (h : m ≤ n) :
    collect f (n-m) = collect f n - collect f m := by
  have he := collect_add f (n-m) m
  rw [tsub_add_cancel_of_le h] at he
  exact eq_tsub_of_add_eq he.symm

omit [Fintype κ] in
theorem public_nonempty (h : (batch a b s t m).Nonempty) (f : ι → κ) :
    (batch (f ∘ a) (f ∘ b) s t (collect f m)).Nonempty := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,mem_batch.mpr ((mem_batch.mp hr).forget f)⟩

theorem public_count [Nonempty ι] (h : (batch a b s t m).Nonempty) (f : ι → κ) :
    (batch (f ∘ a) (f ∘ b) s t (collect f m)).card ≤
    (Fintype.card ι)^(s.card + t.card) * (batch a b s t m).card := by
  have hc := denom (public_nonempty h f)
  obtain ⟨ha,hb⟩ := exists_batch.mp h
  rw [← collect_hist,← collect_hist,← collect_sub f ha,← collect_sub f hb] at hc
  have he := (fact_bounds f (hist a s)).2
  have hg := (fact_bounds f (hist b t)).2
  rw [total_hist] at he hg
  have hp := Nat.mul_pos (Nat.mul_pos (fact_pos m) (fact_pos (hist a s - m)))
    (fact_pos (hist b t - m))
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc _ (batch a b s t m).card,denom h,pow_add]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul (fact_bounds f m).1 (fact_bounds f (hist a s - m)).1)
    (fact_bounds f (hist b t - m)).1)).trans ?_
  rw [hc]
  exact (Nat.mul_le_mul he hg).trans_eq (by ring)

theorem public_log [Nonempty ι] (h : (batch a b s t m).Nonempty) (f : ι → κ) :
    log (batch (f ∘ a) (f ∘ b) s t (collect f m)).card - log (batch a b s t m).card ≤
    (s.card + (t.card:ℝ)) * log (Fintype.card ι) := by
  have hh : (0:ℝ) < (batch (f ∘ a) (f ∘ b) s t (collect f m)).card := by
    exact_mod_cast (public_nonempty h f).card_pos
  have hp := h.card_pos
  have hc := Fintype.card_pos (α := ι)
  have he := log_le_log hh (Nat.cast_le (α := ℝ) |>.mpr (public_count h f))
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,Nat.cast_add] at he
  exact sub_le_iff_le_add.mpr he

end ThreeSat.Matching
