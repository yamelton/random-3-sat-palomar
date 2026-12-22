module
public import ThreeSat.Cavity.Stability
import all ThreeSat.Cavity.Stability
public import ThreeSat.Law.Post
import all ThreeSat.Law.Post
@[expose] public section


/-! Transfer from uniform potential vertices to bounded-density queries. -/

open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity
variable {Ω Γ G I S J A : Type*}
variable {M U : Law Ω} {B : ℝ}

theorem Cap.mono (h : Cap M U B) {C : ℝ} (hc : B ≤ C) : Cap M U C :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hc (U.atom_nn _))

theorem Cap.E (h : Cap M U B) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    M.E f ≤ B * U.E f := by
  let s := M.support ∪ U.support
  rw [M.E_eq_on s subset_union_left,U.E_eq_on s subset_union_right,mul_sum]
  exact sum_le_sum fun x _ =>
    (mul_le_mul_of_nonneg_right (h x) (hf _)).trans_eq (mul_assoc _ _ _)

theorem Cap.map (h : Cap M U B) (f : Ω → Γ) : Cap (M.map f) (U.map f) B :=
  fun y => h.E (fun x => ind (f x = y)) fun _ => ind_nonneg _

theorem Cap.tensor [Fintype J] {P Q : J → Law Ω} (h : ∀ i, Cap (P i) (Q i) B) :
    Cap (Law.tensor P) (Law.tensor Q) (B^Fintype.card J) := by
  intro x
  rw [Law.tensor_atom, Law.tensor_atom]
  have he := prod_le_prod₀ (s := univ) (fun i _ => (P i).atom_nn (x i))
    (fun i _ => h i (x i))
  rwa [prod_mul_distrib,prod_const,card_univ] at he

theorem Cap.bind {P : Law Γ} {K : Γ → Law Ω} (h : ∀ y, 0 < P.atom y → Cap (K y) U B) :
    Cap (P.bind K) U B := by
  intro x
  exact P.E_le fun y hy => h y hy x

theorem Cap.draw_map [Nonempty Ω] [Nonempty Γ] {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty)
    {f : Ω → Γ} (h : ∀ x ∈ s, f x ∈ t) {c : ℕ} (hc : ∀ y, (s.filter (f · = y)).card ≤ c)
    (hb : (t.card:ℝ) * c ≤ B * s.card) (hB : 0 ≤ B) :
    Cap ((Law.draw s).map f) (Law.draw t) B := by
  intro x
  have ha : ((Law.draw s).map f).atom x = ((s.filter (f · = x)).card:ℝ)/s.card := by
    simp [Law.map_atom,Law.mass,Law.E_draw hs,ind]
  rw [ha]
  by_cases hx : x ∈ t
  · have hp : (0:ℝ) < t.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    have hq : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    rw [Law.draw_weight hx,← mul_div_assoc,mul_one,div_le_div_iff₀ hq hp,mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc x)) hp.le).trans hb
  · have hz : s.filter (f · = x) = ∅ := by
      ext z
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun he => hx (he.2 ▸ h _ he.1)
    rw [hz,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg hB (Law.atom_nn _ _)

theorem Cap.dependence [Fintype J] (P : Law A) (X : Γ → A → S) (R : Law Γ)
    (Q : J → Law Ω) (v : Ω → Γ) (f : Ω → S → I)
    (h : ∀ j, Cap ((Q j).map v) R B) :
    (Law.tensor Q).E (fun s => P.dependence (fun j x => f (s j) (X (v (s j)) x))) ≤
      B^Fintype.card J * (Law.tensor (fun _ : J => R)).E
        (fun s => P.dependence (fun j => X (s j))) := by
  have hh := (Cap.tensor h).E (fun s => P.dependence (fun j => X (s j)))
    (fun _ => (Law.tv_range _ _).1)
  rw [← Law.tensor_map Q (fun _ => v)] at hh
  exact le_trans (Law.E_mono _ fun s =>
    P.dependence_project (fun j => X (v (s j))) (fun j => f (s j))) hh

end ThreeSat.Cavity
