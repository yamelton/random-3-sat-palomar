module
public import ThreeSat.Law.Entropy
import all ThreeSat.Law.Entropy
@[expose] public section


/-!
Uniform sampling from finite subsets of any universe. The exceptional
empty-set value is immaterial in a kernel used only on positive atoms.
-/

open Finset OAI.DilutedSpinGlass Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {α β γ : Type*}

def uniformOn (s : Finset α) (h : s.Nonempty) : Law α :=
  letI : NeZero (Fintype.card s) := ⟨by rw [Fintype.card_coe]; exact h.card_pos.ne'⟩
  ofFinite FiniteLaw.uniform (fun i : Fin (Fintype.card s) => ((Fintype.equivFin s).symm i).val)

theorem E_uniformOn (s : Finset α) (h : s.Nonempty) (f : α → ℝ) :
    (uniformOn s h).E f = (∑ x ∈ s, f x)/s.card := by
  letI : NeZero (Fintype.card s) := ⟨by rw [Fintype.card_coe]; exact h.card_pos.ne'⟩
  rw [uniformOn,E_finite,FiniteLaw.uniform_expect,Fintype.card_fin,
    Fintype.sum_equiv (Fintype.equivFin s).symm _ (fun x : s => f x) (fun _ => rfl),
    sum_coe_sort,Fintype.card_coe]

def draw [Nonempty α] (s : Finset α) : Law α :=
  if h : s.Nonempty then uniformOn s h else pure (Classical.arbitrary α)

variable [Nonempty α] {s : Finset α}

theorem E_draw (hs : s.Nonempty) (f : α → ℝ) :
    (draw s).E f = (∑ x ∈ s, f x)/s.card := by
  rw [draw,dif_pos hs,E_uniformOn]

theorem draw_atom (hs : s.Nonempty) (x : α) :
    (draw s).atom x = ind (x ∈ s)/s.card := by
  rw [atom,mass,E_draw hs]
  by_cases hx : x ∈ s <;> simp [ind,hx]

theorem draw_pos (hs : s.Nonempty) (x : α) : 0 < (draw s).atom x ↔ x ∈ s := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [draw_atom hs,lt_div_iff₀ hp,zero_mul]
  by_cases hx : x ∈ s <;> simp [hx]

theorem draw_weight {x : α} (hx : x ∈ s) : (draw s).atom x = 1/(s.card:ℝ) := by
  rw [draw_atom ⟨x,hx⟩,ind_true hx]

theorem draw_support (hs : s.Nonempty) : (draw s).support = s :=
  Finset.ext fun x => ((draw s).mem x).trans (draw_pos hs x)

theorem draw_H (hs : s.Nonempty) : (draw s).H = log s.card := by
  conv_rhs => rw [← (draw s).E_const (log s.card)]
  apply E_congr_pos
  intro x hx
  rw [draw_weight ((draw_pos hs _).mp hx),one_div,log_inv,neg_neg]

theorem draw_bij [Nonempty β] {t : Finset β} (hs : s.Nonempty) (f : α → β) (g : β → α)
    (hf : ∀ x ∈ s, f x ∈ t) (hg : ∀ y ∈ t, g y ∈ s)
    (hgf : ∀ x ∈ s, g (f x) = x) (hfg : ∀ y ∈ t, f (g y) = y) :
    (draw s).map f = draw t := by
  obtain ⟨x,hx⟩ := hs
  apply Law.ext
  intro k
  rw [E_map,E_draw ⟨_,hx⟩,E_draw ⟨_,hf _ hx⟩,card_nbij' f g hf hg hgf hfg]
  exact congrArg (· / (t.card:ℝ)) (sum_nbij' f g hf hg hgf hfg fun _ _ => rfl)

theorem draw_disintegrate [Nonempty β] [Nonempty γ] {t : α → Finset β} {u : Finset γ}
    {d : ℕ} (hs : s.Nonempty) (hd : 0 < d) (ht : ∀ x ∈ s, (t x).card = d)
    (f : α → β → γ) (g : γ → α) (j : γ → β)
    (hf : ∀ x ∈ s, ∀ y ∈ t x, f x y ∈ u) (hg : ∀ z ∈ u, g z ∈ s ∧ j z ∈ t (g z))
    (hgf : ∀ x ∈ s, ∀ y ∈ t x, g (f x y) = x ∧ j (f x y) = y)
    (hfg : ∀ z ∈ u, f (g z) (j z) = z) :
    (draw s).bind (fun x => (draw (t x)).map (f x)) = draw u := by
  let a : (Σ _ : α, β) → γ := fun z => f z.1 z.2
  let b : γ → (Σ _ : α, β) := fun z => ⟨g z,j z⟩
  have ha : ∀ z ∈ s.sigma t, a z ∈ u :=
    fun z hz => hf _ (mem_sigma.mp hz).1 _ (mem_sigma.mp hz).2
  have hb : ∀ z ∈ u, b z ∈ s.sigma t := fun z hz => mem_sigma.mpr (hg z hz)
  have hc : ∀ z ∈ s.sigma t, b (a z) = z := by
    rintro ⟨x,y⟩ h
    obtain ⟨he,hj⟩ := hgf x (mem_sigma.mp h).1 y (mem_sigma.mp h).2
    simp [b,a,he,hj]
  have hs' : (s.sigma t).Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact sigma_nonempty.mpr ⟨x,hx,card_pos.mp (by rw [ht _ hx]; exact hd)⟩
  letI : Nonempty (Σ _ : α, β) := ⟨hs'.choose⟩
  rw [← draw_bij hs' a b ha hb hc hfg]
  have he : (s.sigma t).card = s.card*d := by
    rw [card_sigma,sum_congr rfl ht,sum_const,smul_eq_mul]
  apply Law.ext
  intro k
  simp only [E_bind,E_map,E_draw hs,E_draw hs',sum_sigma,he,Nat.cast_mul]
  rw [mul_comm (s.card:ℝ),← div_div,sum_div _ _ (d:ℝ)]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [E_draw (card_pos.mp (by rw [ht x hx]; exact hd)),ht x hx]

end ThreeSat.Discrete.Law
