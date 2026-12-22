module
public import ThreeSat.Matching.Edit
import all ThreeSat.Matching.Edit
@[expose] public section


open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β ι κ Ω J K : Type*}

theorem log_nat_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : log m ≤ log n :=
  log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem code_step [Fintype ι] {a : α → ι} {b : β → ι} {s : Finset α} {t : Finset β}
    {m : ι → ℕ} {i : ι} (h : (batch a b s t (m + unitCount i)).Nonempty) :
    |code a b s t (m + unitCount i) - code a b s t m| ≤ log (s ×ˢ t).card := by
  obtain ⟨hl,hr⟩ := exists_batch.mp h
  have H := batch_unit a b s t m i
  have hv : (batch a b s t m).Nonempty :=
    exists_batch.mpr ⟨le_trans le_self_add hl,le_trans le_self_add hr⟩
  have hp := h.card_pos
  have hp' := hv.card_pos
  have ha : m i < hist a s i := by simpa [unitCount,Nat.succ_le_iff] using hl i
  have hb : m i < hist b t i := by simpa [unitCount,Nat.succ_le_iff] using hr i
  have hc := ha.trans_le (show hist a s i ≤ s.card from card_filter_le _ _)
  have hd := hb.trans_le (show hist b t i ≤ t.card from card_filter_le _ _)
  have hm : m i + 1 ≤ (s ×ˢ t).card := by
    rw [card_product]
    exact (show m i + 1 ≤ s.card from hc).trans (Nat.le_mul_of_pos_right _ (by omega))
  let d := (hist a s i - m i)*(hist b t i - m i)
  have h₀ : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb)
  have h₁ : d ≤ (s ×ˢ t).card := by
    rw [card_product]
    exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (card_filter_le _ _))
      ((Nat.sub_le _ _).trans (card_filter_le _ _))
  have hi := congrArg (fun z : ℕ => log z) H
  change log ((↑((batch a b s t (m + unitCount i)).card * (m i + 1)):ℝ)) =
    log ((↑((batch a b s t m).card * d):ℝ)) at hi
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hi
  have he (j : ℕ) (hj : 0 < j) : 0 ≤ log j :=
    log_nonneg (by exact_mod_cast hj)
  rw [code,code,abs_le]
  exact ⟨by linarith only [hi,he d h₀,log_nat_mono (Nat.succ_pos _) hm],
    by linarith only [hi,he _ (Nat.succ_pos (m i)),log_nat_mono h₀ h₁]⟩

def seen (I : Law (List J)) (X : J → Ω → K) (P : Law (Ω × Edges α β)) :=
  Pin.display I P Prod.snd (fun j z => X j z.1)

def pinned [Fintype ι] (I : Law (List J)) (X : J → Ω → K) (P : Law Ω)
    (a : Ω → α → ι) (b : Ω → β → ι) (s : Finset α) (t : Finset β) (m : ι → ℕ)
    (f : ι → κ) (l : α → κ) (r : β → κ) :=
  code l r s t (collect f m) - (seen I X (graph P a b s t m)).H + I.H

variable [Fintype ι] {P : Law Ω} {a : Ω → α → ι} {b : Ω → β → ι}
    {s : Finset α} {t : Finset β} {m : ι → ℕ} {f : ι → κ} {l : α → κ} {r : β → κ}

theorem pin_bounds [Fintype K] (I : Law (List J)) (X : J → Ω → K) :
    deficit P a b s t m f l r - I.E (fun xs => (xs.length:ℝ)) * log (Fintype.card K) ≤
      pinned I X P a b s t m f l r ∧
    pinned I X P a b s t m f l r ≤ deficit P a b s t m f l r := by
  let G := graph P a b s t m
  let Y := fun j (z : Ω × Edges α β) => X j z.1
  have hu := Pin.display_le I G Prod.snd Y
  have hl := Pin.display_more I G Prod.snd Y
  unfold pinned deficit seen
  change _ - G.entropy _ - _ ≤ _ - (Pin.display I G Prod.snd Y).H + _ ∧
    _ - (Pin.display I G Prod.snd Y).H + _ ≤ _ - G.entropy _
  constructor <;> linarith only [hu,hl]

theorem seen_step [Nonempty α] [Nonempty β] {i : ι}
    (h : Feasible P a b s t (m + unitCount i)) (I : Law (List J)) (X : J → Ω → K) :
    |(seen I X (graph P a b s t (m + unitCount i))).H -
      (seen I X (graph P a b s t m)).H| ≤ log (s ×ˢ t).card := by
  rw [seen,seen,Pin.display_entropy,Pin.display_entropy,add_sub_add_left_eq_sub,← Law.E_sub]
  apply le_trans (I.E_abs _)
  apply I.E_le
  intro xs _
  exact single_visible h (Pin.read X xs)

theorem pinned_step [Nonempty α] [Nonempty β] [Fintype κ] {i : ι}
    (h : Feasible P a b s t (m + unitCount i)) (hv : Visible P a b s t f l r)
    (I : Law (List J)) (X : J → Ω → K) :
    |pinned I X P a b s t (m + unitCount i) f l r - pinned I X P a b s t m f l r| ≤
      2 * log (s ×ˢ t).card := by
  have hs : (batch l r s t (collect f (m + unitCount i))).Nonempty := by
    have H := visible_support h hv
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp (mt (fun h => h.mono H) hn)
    have hc := Law.total ((graph P a b s t (m + unitCount i)).map Prod.snd)
    rw [he,sum_empty] at hc
    exact zero_ne_one hc
  rw [collect_add,collect_unit] at hs
  rw [pinned,pinned,collect_add,collect_unit,add_sub_add_right_eq_sub,sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (code_step hs) (seen_step h I X))

end ThreeSat.Matching
