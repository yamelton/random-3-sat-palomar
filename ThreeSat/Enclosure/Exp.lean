module
public import ThreeSat.Enclosure.Complex
import all ThreeSat.Enclosure.Complex
public import Mathlib.Analysis.Complex.Basic
@[expose] public section


/-! Twenty Taylor coefficients at a reduced argument, then twenty-six
squarings. The discarded tail is at most one unit before squaring. -/
open Real Finset Set
open scoped Classical ComplexConjugate
noncomputable section

namespace ThreeSat.Enclosure

set_option exponentiation.threshold 1024


section
variable {a : Box} {x : ℝ}

theorem Holds.series (h : Holds a x) (m : ℕ) :
    Holds (a.series m).1 (x^m/m.factorial) ∧
    Holds (a.series m).2 (∑ i ∈ range m, x^i/i.factorial) := by
  induction m with
  | zero => simp [Box.series,one,zero]
  | succ n ih =>
    rw [Box.series,sum_range_succ]
    refine ⟨?_,ih.2.add ih.1⟩
    have hh := (ih.1.mul h).div (show 0 < (n:ℤ)+1 by positivity)
    rw [pow_succ,Nat.factorial_succ]
    push_cast at hh ⊢
    rw [mul_comm ((n:ℝ)+1) (↑n.factorial),← div_div,← div_mul_eq_mul_div]
    exact hh

theorem Holds.square (h : Holds a x) (m : ℕ) :
    Holds (a.square m) (x^(2^m:ℕ)) := by
  induction m with
  | zero => simpa [Box.square]
  | succ n ih =>
    rw [Box.square,pow_succ 2, pow_mul,sq]
    exact ih.mul ih

theorem Holds.small_exp (h : Holds a x) (hx : |x| ≤ 1/2^13) :
    Holds ((a.series 20).2.grow 1) (Real.exp x) := by
  refine (h.series 20).2.grow ?_
  have he := Real.exp_bound (hx.trans (by norm_num)) (n:=20) (by decide)
  refine (mul_le_mul_of_nonneg_right he dpos.le).trans ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 20
  norm_num [D,Nat.factorial] at hh ⊢
  linarith only [hh]

theorem Holds.exp (h : Holds a x) (hx : |x| ≤ 2^13) :
    Holds a.evalExp (Real.exp x) := by
  have hh := h.div (show (0:ℤ) < 2^26 by positivity)
  simp only [Int.cast_pow,Int.cast_ofNat] at hh
  have hu : |x/2^26| ≤ 1/2^13 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^26),div_le_iff₀ (by positivity)]
    linarith only [hx]
  have hw := (hh.small_exp hu).square 26
  rw [← Real.exp_nat_mul] at hw
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hw
  rw [mul_div_cancel₀ _ (show (2:ℝ)^26 ≠ 0 by norm_num)] at hw
  exact hw
end

section
variable {a : CBox} {x : ℂ}

theorem Has.series (h : Has a x) (m : ℕ) :
    Has (a.series m).1 (x^m/m.factorial) ∧
    Has (a.series m).2 (∑ i ∈ range m, x^i/i.factorial) := by
  induction m with
  | zero => simp [CBox.series,c_one,c_zero]
  | succ n ih =>
    rw [CBox.series,sum_range_succ]
    refine ⟨?_,ih.2.add ih.1⟩
    have hh := (ih.1.mul h).div (show 0 < (n:ℤ)+1 by positivity)
    rw [pow_succ,Nat.factorial_succ]
    push_cast at hh ⊢
    rw [mul_comm ((n:ℂ)+1) (↑n.factorial),← div_div,← div_mul_eq_mul_div]
    exact hh

theorem Has.square (h : Has a x) (m : ℕ) :
    Has (a.square m) (x^(2^m:ℕ)) := by
  induction m with
  | zero => simpa [CBox.square]
  | succ n ih =>
    rw [CBox.square,pow_succ 2, pow_mul,sq]
    exact ih.mul ih

theorem Has.small_exp (h : Has a x) (hx : ‖x‖ ≤ 1/2^13) :
    Has ((a.series 20).2.grow 1) (Complex.exp x) := by
  refine (h.series 20).2.grow ?_
  have he := Complex.exp_bound (hx.trans (by norm_num)) (n:=20) (by decide)
  refine (mul_le_mul_of_nonneg_right he dpos.le).trans ?_
  have hh := pow_le_pow_left₀ (norm_nonneg _) hx 20
  norm_num [D,Nat.factorial] at hh ⊢
  linarith only [hh]

theorem Has.exp (h : Has a x) (hx : ‖x‖ ≤ 2^13) :
    Has a.evalExp (Complex.exp x) := by
  have hh := h.div (show (0:ℤ) < 2^26 by positivity)
  simp only [Int.cast_pow,Int.cast_ofNat] at hh
  have hu : ‖x/2^26‖ ≤ 1/2^13 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
    linarith only [hx]
  have hw := (hh.small_exp hu).square 26
  rw [← Complex.exp_nat_mul] at hw
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hw
  rw [mul_div_cancel₀ _ (show (2:ℂ)^26 ≠ 0 by norm_num)] at hw
  exact hw
end
end ThreeSat.Enclosure
