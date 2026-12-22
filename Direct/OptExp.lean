module
public import Direct.OptCone
import all Direct.OptCone
@[expose] public section


/-! Two inequalities for Poisson factors. The coefficients of both
exp(x)-1-x and x exp(x)-(exp(x)-1) are nonnegative. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


open ThreeSat.Upper (row_mul)

namespace Preserves

variable {u : ℕ → ℝ}

theorem exponential (hu : Preserves u) : Preserves (fun j => Real.exp (u j)) := by
  apply series (a:=fun n j => ((n.factorial:ℝ)⁻¹) * u j ^ n)
    (fun n => (hu.pow n).scale (by positivity))
  intro j
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ (u j)).congr_fun (fun n => by ring)

theorem tail (hu : Preserves u) :
    Preserves (fun j => Real.exp (u j) - 1 - u j) := by
  apply series (a:=fun n j => (((n+2).factorial:ℝ)⁻¹) * u j ^ (n+2))
    (fun n => (hu.pow (n+2)).scale (by positivity))
  intro j
  have H := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp ℝ (u j))
  rw [← Real.exp_eq_exp_ℝ] at H
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one, ← sub_sub] at H
  exact H.congr_fun (fun n => by ring)

theorem excess (hu : Preserves u) :
    Preserves (fun j => u j * Real.exp (u j) - (Real.exp (u j) - 1)) := by
  apply series (a:=fun n j => ((n.factorial:ℝ)⁻¹ - ((n+1).factorial:ℝ)⁻¹) * u j ^ (n+1))
  · intro n
    apply (hu.pow (n+1)).scale
    apply sub_nonneg.mpr
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  intro j
  rw [Real.exp_eq_exp_ℝ]
  have h := NormedSpace.expSeries_div_hasSum_exp ℝ (u j)
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, Nat.factorial_zero, pow_zero, Nat.cast_one, div_one] at h'
  exact ((h.mul_left (u j)).sub h').congr_fun (fun n => by ring)

theorem exp_shift (hu : Preserves u) (a : ℝ) :
    Preserves (fun j => Real.exp (u j - a)) := by
  simpa only [Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp a)⁻¹] using
    hu.exponential.scale (inv_nonneg.mpr (Real.exp_pos a).le)

end Preserves

variable {u v w : ℕ → ℝ}

/-- In a nonnegative increment v+w, retain the term with one v. -/
theorem step_bound (hu : Preserves u) (hv : Preserves v) (hw : Preserves w)
    (a : ℝ) (k : ℕ) :
    row k (fun j => Real.exp (u j - a)) +
        row k (fun j => Real.exp (u j - a) * v j) ≤
      row k (fun j => Real.exp (u j + (v j + w j) - a)) := by
  have h := ((hu.exp_shift a).mul (((hv.add hw).tail).add hw)).nonneg k
  apply sub_nonneg.mp
  rw [← row_add, ← row_sub]
  refine h.trans_eq ?_
  congr 1
  funext j
  rw [show u j + (v j + w j) - a = u j - a + (v j + w j) by ring,Real.exp_add (u j - a)]
  ring

/-- Count a deleted term at most once per copy. -/
theorem loss_bound (hu : Preserves u) (hv : Preserves v) (a : ℝ) (k : ℕ) :
    row k (fun j => Real.exp (u j + v j - a)) -
        row k (fun j => Real.exp (u j + v j - a) * v j) ≤
      row k (fun j => Real.exp (u j - a)) := by
  have h := ((hu.exp_shift a).mul hv.excess).nonneg k
  apply sub_nonneg.mp
  rw [← row_sub, ← row_sub]
  refine h.trans_eq ?_
  congr 1
  funext j
  rw [show u j + v j - a = u j - a + v j by ring,Real.exp_add]
  ring

end Random3SAT.Optimal
