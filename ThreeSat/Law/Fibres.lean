module
public import ThreeSat.Law.Uniform
import all ThreeSat.Law.Uniform
@[expose] public section


/-! Regular fibres of a counting map. -/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {α β γ : Type*}

structure Regular (s : Finset α) (t : α → Finset β) (u : Finset γ) (d : ℕ)
    (f : α → β → γ) (g : γ → α) (j : γ → β) : Prop where
  degree : ∀ x ∈ s, (t x).card = d
  make : ∀ x ∈ s, ∀ y ∈ t x, f x y ∈ u
  read : ∀ z ∈ u, g z ∈ s ∧ j z ∈ t (g z)
  parse : ∀ x ∈ s, ∀ y ∈ t x, g (f x y) = x ∧ j (f x y) = y
  rebuild : ∀ z ∈ u, f (g z) (j z) = z

namespace Regular

variable {s : Finset α} {t : α → Finset β} {u : Finset γ} {d : ℕ}
    {f : α → β → γ} {g : γ → α} {j : γ → β}
    (h : Regular s t u d f g j)
include h

theorem card_eq : u.card = s.card * d := by
  let a : (Σ _ : α, β) → γ := fun z => f z.1 z.2
  let b : γ → (Σ _ : α, β) := fun z => ⟨g z,j z⟩
  have hc : (s.sigma t).card = u.card := by
    refine card_nbij' a b ?_ ?_ ?_ h.rebuild
    · exact fun z hz => h.make _ (mem_sigma.mp hz).1 _ (mem_sigma.mp hz).2
    · exact fun z hz => mem_sigma.mpr (h.read z hz)
    · rintro ⟨x,y⟩ hxy
      obtain ⟨he,hj⟩ := h.parse x (mem_sigma.mp hxy).1 y (mem_sigma.mp hxy).2
      simp [b,a,he,hj]
  rw [← hc,card_sigma,sum_congr rfl h.degree,sum_const,smul_eq_mul]

theorem draw_eq [Nonempty α] [Nonempty β] [Nonempty γ] (hu : u.Nonempty) :
    draw u = (draw s).bind fun x => (draw (t x)).map (f x) := by
  have hp := hu.card_pos
  rw [h.card_eq] at hp
  exact (draw_disintegrate (card_pos.mp (Nat.pos_of_mul_pos_right hp))
    (Nat.pos_of_mul_pos_left hp) h.degree f g j h.make h.read h.parse h.rebuild).symm

theorem joint_eq [Nonempty α] [Nonempty β] [Nonempty γ] (hu : u.Nonempty) :
    (draw u).map (fun z => (g z,j z)) = (draw s).joint (fun x => draw (t x)) := by
  have hp := hu.card_pos
  rw [h.card_eq] at hp
  have hs := card_pos.mp (Nat.pos_of_mul_pos_right hp)
  rw [h.draw_eq hu]
  apply Law.ext
  intro k
  simp only [E_map,E_bind,E_joint]
  apply E_congr_pos
  intro x hx
  have hx' := (draw_pos hs x).mp hx
  have ht : (t x).Nonempty := card_pos.mp (by rw [h.degree x hx']; exact Nat.pos_of_mul_pos_left hp)
  apply E_congr_pos
  intro y hy
  obtain ⟨hg,hj⟩ := h.parse x hx' y ((draw_pos ht y).mp hy)
  rw [hg,hj]

end Regular

variable [Nonempty α] {s : Finset α}

theorem draw_mass (hs : s.Nonempty) (A : α → Prop) [DecidablePred A] :
    (draw s).mass A = ((s.filter A).card:ℝ)/s.card := by
  rw [mass,E_draw hs]
  have H := sum_filter (s := s) A (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at H
  rw [H]
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases h : A x <;> simp [h]

theorem draw_condition (hs : s.Nonempty) {A : α → Prop} [DecidablePred A] (hu : (s.filter A).Nonempty) :
    (draw s).given A = draw (s.filter A) := by
  have hs' : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hu' : (0:ℝ) < (s.filter A).card := by exact_mod_cast hu.card_pos
  have hp : 0 < (draw s).mass A := by rw [draw_mass hs]; positivity
  apply Law.ext
  intro f
  rw [E_given _ hp,draw_mass hs,E_draw hs,E_draw hu,div_div_div_cancel_right₀ hs'.ne']
  simp [ind,← sum_filter]

end ThreeSat.Discrete.Law
