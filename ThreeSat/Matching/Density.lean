module
public import ThreeSat.Matching.Pattern
import all ThreeSat.Matching.Pattern
public import ThreeSat.Cavity.Partners
import all ThreeSat.Cavity.Partners
@[expose] public section


/-! Exact likelihoods of the partner choices before taking any limit. -/

open Finset ThreeSat.Discrete ThreeSat.Cavity
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ : Type*}

theorem draw_cap [Nonempty α] {s t : Finset α} (hs : s.Nonempty) (hst : s ⊆ t) :
    Cap (Law.draw s) (Law.draw t) ((t.card:ℝ) / s.card) := by
  intro x
  have ht := hs.mono hst
  have ht' : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  rw [Law.draw_atom hs,Law.draw_atom ht]
  by_cases hx : x ∈ s
  · rw [ind_true hx,ind_true (hst hx)]
    field_simp
    exact le_rfl
  · rw [ind_false hx,zero_div]
    exact mul_nonneg (by positivity) (div_nonneg (ind_nonneg _) (by positivity))

theorem draw_ratio [Nonempty α] {s t : Finset α} (hs : s.Nonempty) {x : α} (hx : x ∈ t) :
    ratio (Law.draw s) (Law.draw t) x = ind (x ∈ s) * ((t.card:ℝ) / s.card) := by
  rw [ratio,Law.draw_weight hx,Law.draw_atom hs]
  rw [one_div,div_inv_eq_mul]
  ring

variable {a : α → ι} {b : β → ι} {s j : Finset α} {t : Finset β} {m : ι → ℕ}
    {r p : Edges α β} {e : α × β} {i : ι}

theorem partners_sub [Fintype ι] (f : ι → κ) (a : α → ι) (b : β → ι) (j : Finset α)
    (t : Finset β) (r : Edges α β) :
    partners a b j t r ⊆ partners (f ∘ a) (f ∘ b) j t r := by
  intro p hp
  have H := (mem_batch.mp hp).forget f
  rw [collect_hist] at H
  exact mem_batch.mpr H

theorem partners_iff [Fintype ι] [Fintype κ] {f : ι → κ}
    (hp : p ∈ partners (f ∘ a) (f ∘ b) j t r) :
    p ∈ partners a b j t r ↔ ∀ e ∈ p, a e.1 = b e.2 := by
  refine ⟨fun h => (mem_batch.mp h).agree,?_⟩
  have H := mem_batch.mp hp
  intro he
  refine mem_batch.mpr ⟨H.toValid,he,?_⟩
  rw [← hist_image a H.first]
  exact congrArg (hist a) H.all_left

theorem choices_sub (f : ι → κ) (a : α → ι) (b : β → ι) (s : Finset α)
    (t : Finset β) (i : ι) (r : Edges α β) :
    choices a b s t i r ⊆ choices (f ∘ a) (f ∘ b) s t (f i) r := by
  intro e he
  obtain ⟨hh,h₁,h₂⟩ := mem_choices.mp he
  exact mem_choices.mpr ⟨hh,congrArg f h₁,congrArg f h₂⟩

theorem edge_ratio [Nonempty α] [Nonempty β] {f : ι → κ}
    (h : (choices a b s t i r).Nonempty)
    (he : e ∈ choices (f ∘ a) (f ∘ b) s t (f i) r) :
    ratio (Law.draw (choices a b s t i r))
      (Law.draw (choices (f ∘ a) (f ∘ b) s t (f i) r)) e =
      ind (a e.1 = i ∧ b e.2 = i) *
      (((choices (f ∘ a) (f ∘ b) s t (f i) r).card:ℝ) / (choices a b s t i r).card) := by
  rw [draw_ratio h he,mem_choices,and_iff_right (mem_choices.mp he).1]

theorem vertex_ratio [Fintype ι] [Fintype κ] {f : ι → κ} (hv : Fills a b s t m r)
    (h : (partners a b j t r).Nonempty) (hp : p ∈ partners (f ∘ a) (f ∘ b) j t r) :
    ratio (Law.draw (partners a b j t r))
      (Law.draw (partners (f ∘ a) (f ∘ b) j t r)) p =
      ind (∀ e ∈ p, a e.1 = b e.2) *
      ((ways (hist (f ∘ b) t - collect f m) (hist (f ∘ a) j):ℝ) /
        ways (hist b t - m) (hist a j)) := by
  rw [draw_ratio h hp,partners_iff hp,partners_card hv,partners_card (hv.forget f)]

end ThreeSat.Matching
