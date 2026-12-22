module
public import ThreeSat.Model.StarMix
import all ThreeSat.Model.StarMix
@[expose] public section


/-! The cost of the vertex insertion experiment, with random mask. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity

def maskedScore (a : T.L.A) (ε : ℝ) (Q : T.Array) :=
  ∑ j : T.L.Pattern a, T.L.mask ε j * (T.starRequest j).score Q

def maskedCost (W : Window T.C) (b : ℕ) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : T.L.A) :=
  average (T.starBase W b he a) (T.starAct W b a) (T.vertexUniform a)

theorem maskedCost_eq (W : Window T.C) (b : ℕ) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (a : T.L.A) :
    T.maskedCost W b he a =
      ∑ j : T.L.Pattern a, T.L.mask ε j * (T.starRequest j).increment W b := by
  rw [maskedCost,average,starBase,Law.E_prod,Law.E_comm,Law.E_full]
  apply sum_congr rfl
  intro j _
  rw [Face.masks_atom]
  rfl

theorem maskedScore_eq (a : T.L.A) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (Q : T.Array) :
    T.maskedScore a ε Q = (T.L.masks he a).E fun j => (T.starRequest j).score Q := by
  rw [Law.E_full]
  simp only [maskedScore,Face.masks_atom]

theorem masked_bound (a : T.L.A) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (Q : T.Array) :
    |T.maskedScore a ε Q| ≤ ∑ j : T.L.Pattern a, (T.starRequest j).ceiling := by
  rw [T.maskedScore_eq a he]
  exact (Law.E_abs _ _).trans <| Law.E_le _ fun j _ =>
    ((T.starRequest j).toRequest.score_bound Q).trans
      (single_le_sum (f := fun i : T.L.Pattern a => (T.starRequest i).ceiling)
        (fun i _ => (T.starRequest i).toRequest.ceiling_nn) (mem_univ j))

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem star_comparison (a : T.L.A) :
    ∀ᶠ b in atTop, Capped (T.starBase W b h.range a) (T.starAct W b a)
      (T.vertexUniform a) (T.starBound a) := by
  filter_upwards [eventually_all.mpr fun j : T.L.Pattern a =>
    Insertion.AccurateLimit.capped (D := T.starRequest j) (star_limit j) h] with b hb g hg
  exact (hb g.2 g.1 ((Law.prod_pos _ _ g).mp hg).1).mono (T.star_le g.2)

theorem star_fee (a : T.L.A) :
    Tendsto (fun b => T.starFee (W.weights b) (W.keep b) (T.pins b) a -
      T.maskedCost W b h.range a) atTop (𝓝 0) := by
  have ht := tv_observed (h.star_draws a) (fun _ => T.starView a)
  simp_rw [T.star_observed] at ht
  exact charge_limit (P := fun b => (T.drawVertex W T.pins a b).draws)
    (Q := fun b => T.starBase W b h.range a) (K := fun b => T.starAct W b a)
    (U := T.vertexUniform a) (T.one_star a) (h.star_cap a) (h.star_comparison a) ht

theorem star_cost (a : T.L.A) :
    Tendsto (fun b => T.maskedCost W b h.range a -
      (T.seen W b).E (fun g => T.maskedScore a ε (T.empirical W b g))) atTop (𝓝 0) := by
  have H := tendsto_finset_sum (univ : Finset (T.L.Pattern a)) fun j _ =>
    (Insertion.AccurateLimit.score (D := T.starRequest j) (star_limit j) h).const_mul
      (T.L.mask ε j)
  simp only [mul_zero,sum_const_zero,mul_sub,sum_sub_distrib] at H
  simp only [maskedCost_eq,maskedScore,Law.E_sum,Law.E_scale]
  exact H

theorem star_charge (a : T.L.A) :
    Tendsto (fun b => T.starCharge W T.pins a b -
      T.L.mass a * (T.seen W b).E
        (fun g => T.maskedScore a ε (T.empirical W b g))) atTop (𝓝 0) := by
  have hx := (h.star_fee a).add (h.star_cost a)
  simp only [sub_add_sub_cancel,zero_add] at hx
  refine charge_weight (h.vertex_bias T.pins a).size.lim hx ?_
    (B := ∑ j : T.L.Pattern a, (T.starRequest j).ceiling)
  exact Eventually.of_forall fun _ => (Law.E_abs _ _).trans
    (Law.E_le _ fun _ _ => T.masked_bound a h.range _)

end Runs

end Template
end ThreeSat.Model
