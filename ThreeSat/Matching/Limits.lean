module
public import ThreeSat.Matching.Scale
import all ThreeSat.Matching.Scale
@[expose] public section


/-! The limiting deletion and insertion probabilities. -/

open Finset Filter Real
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ : Type*} [Fintype ι] {l : Filter α} {N : α → ℝ}
    {s m : α → ι → ℕ} {S : ι → ℝ} {a : β → ι} {u j : Finset β} {ε : ℝ}

theorem hist_power (a : β → ι) (u : Finset β) (S : ι → ℝ) :
    ∏ i, S i ^ hist a u i = ∏ x ∈ u, S (a x) := by
  have H := prod_fiberwise_of_maps_to (s := u) (t := univ) (g := a)
    (fun x _ => mem_univ _) (fun x => S (a x))
  rw [← H]
  apply prod_congr rfl
  intro i _
  have he : (∏ x ∈ cell a u i, S (a x)) = ∏ _x ∈ cell a u i, S i :=
    prod_congr rfl fun x hx => congrArg S (mem_cell.mp hx).2
  rw [prod_const] at he
  exact he.symm

theorem partner_limit [Fintype κ] {z : α → κ → ℕ} {Z : κ → ℝ} (f : ι → κ)
    (hs : Scaled l N s S) (hz : Scaled l N z Z) (hN : Tendsto N l atTop)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z) (h : ∀ x ∈ j, 0 < S (a x)) :
    Tendsto (fun n => (ways (z n) (hist (f ∘ a) j):ℝ) / ways (s n) (hist a j)) l
      (𝓝 (∏ x ∈ j, (Z (f (a x)) / S (a x)))) := by
  erw [prod_div_distrib,← hist_power a j S,← hist_power (f ∘ a) j Z]
  refine hs.ratio hz hN hS hZ (by rw [total_hist,total_hist]) ?_
  intro i hi
  obtain ⟨x,hx⟩ := card_pos.mp hi
  have hx' := mem_cell.mp hx
  rw [← hx'.2]
  exact h _ hx'.1

theorem chance_limit (hs : Scaled l N s S)
    (hm : Scaled l N m (fun i => (1-ε)*S i)) (hN : Tendsto N l atTop)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (hS : 0 ≤ S) (hj : j ⊆ u) (h : ∀ x ∈ u, 0 < S (a x)) :
    Tendsto (fun n => chance (s n) (m n) (hist a u) (hist a j)) l
      (𝓝 ((1-ε)^j.card * ε^(u.card-j.card))) := by
  have ha (i : ι) := hS i
  have h₀ : 0 ≤ (fun i => (1-ε)*S i) :=
    fun i => mul_nonneg (sub_nonneg.mpr he.2) (ha _)
  have h₁ : (fun i => (1-ε)*S i) ≤ S := fun i =>
    mul_le_of_le_one_left (ha i) (sub_le_self _ he.1)
  have hb : Scaled l N (fun n => s n - m n) (fun i => ε*S i) := by
    have H := hs.sub hm hN h₁
    rwa [show S - (fun i => (1-ε)*S i) = (fun i => ε*S i) by funext; simp; ring] at H
  have h₂ : 0 ≤ (fun i => ε*S i) := fun i => mul_nonneg he.1 (ha _)
  have hp : 0 < ∏ x ∈ u, S (a x) := prod_pos h
  have hL := hm.ways hN h₀ (hist a j)
  have hR := hb.ways hN h₂ (hist a (u \ j))
  have hD := hs.ways hN hS (hist a u)
  rw [total_hist,hist_power] at hL hR hD
  have H := (hL.mul hR).div hD hp.ne'
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset hj] at H
  have HC := prod_sdiff hj (f := fun x => S (a x))
  have H' (x y : ℝ) :
      (x * (∏ i ∈ j, S (a i))) * (y * (∏ i ∈ u\j, S (a i))) / (∏ i ∈ u, S (a i)) = x*y := by
    rw [div_eq_iff hp.ne',← HC]
    ring
  rw [H'] at H
  refine H.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.div_apply,chance,hist_sdiff _ hj,div_mul_div_comm,← pow_add,
    Nat.add_sub_of_le (card_le_card hj),div_div_div_cancel_right₀ (pow_pos hn _).ne']

end ThreeSat.Matching
