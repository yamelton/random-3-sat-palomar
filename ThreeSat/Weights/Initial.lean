module
public import ThreeSat.Weights.Gamma
import all ThreeSat.Weights.Gamma
public import ThreeSat.Enclosure.Exp
import all ThreeSat.Enclosure.Exp
public import SatGrid
import all SatGrid
@[expose] public section


/-! Certified evaluation of the sample weights. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Weights

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open Complex (I)

open ThreeSat.Spectrum ThreeSat.Mesh

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


theorem pi_ok : Holds piBox π := by
  apply Holds.widen (rat _ (by positivity)) (rat _ (by positivity))
  · norm_num; linarith only [Real.pi_gt_d20]
  · norm_num; linarith only [Real.pi_lt_d20]

theorem base_ok (n : ℕ) : Holds (base n) (ab n) := by
  simpa only [base,ab,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Int.cast_one] using
    rat ((n:ℤ)+1) (show (0:ℤ)<2 by decide)

theorem rho_ok {x : Box} {t : ℝ} (h : Holds x t) (ht : t ∈ Icc (1/1000:ℝ) 1000)
    (n : ℕ) : Holds (rho x n) (density n t) := by
  have hp : 0 < t := by linarith only [ht.1]
  have hu : |π*t| ≤ 2^13 := by
    rw [abs_of_pos (mul_pos pi_pos hp)]
    exact (mul_le_mul pi_lt_four.le ht.2 hp.le (by norm_num)).trans (by norm_num)
  have he := (pi_ok.mul h).exp hu
  have hf := (pi_ok.mul h).neg.exp (by rwa [abs_neg])
  have hg (u : ℝ) (hu : 1/1000 ≤ u) : 1 ≤ u*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hu dpos.le)
    norm_num [D]
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [rho,initial_even,cosh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),one_div]
    exact (he.add hf).recip (hg _ (by linarith only [Real.exp_pos (-(π*t)), Real.one_le_exp_iff.mpr (mul_pos pi_pos hp).le]))
  | one =>
    rw [rho,initial_odd t hp.ne',sinh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact h.quot (he.sub hf) (hg _ (by
      have hh := mul_le_mul pi_gt_three.le ht.1 (by norm_num) pi_pos.le
      linarith only [hh,Real.add_one_le_exp (π*t),Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_pos pi_pos hp).le)]))
  | more n ih _ =>
    rw [rho,density_step,sq,sq,← div_div]
    have hh := ((ih.mul (((base_ok n).mul (base_ok n)).add (h.mul h))).div
      (show 0 < (n:ℤ)+1 by positivity)).div (show 0 < (n:ℤ)+2 by positivity)
    push_cast at hh
    exact hh

theorem even (t : ℝ) (n : ℕ) : density n |t| = density n t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,density,density,Complex.ofReal_neg,arg_real,Complex.Gamma_conj,
    Complex.norm_conj]

end ThreeSat.Weights
