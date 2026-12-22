module
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SPA.I
set_option exponentiation.threshold 1024

def oddTerm (x q : ℝ) (j : ℕ) := x*q^j/((2*j+1:ℕ):ℝ)

private theorem odd_tail {x q L a b : ℝ} (h : HasSum (oddTerm x q) L) (ax : |x|≤a) (bq : |q|≤b)
    (b1 : b<1) (N : ℕ) :
    |L-(∑ j ∈ Finset.range N,oddTerm x q j)| ≤ a*b^N*(1-b)⁻¹ := by
  have a0 := (abs_nonneg x).trans ax
  have b0 := (abs_nonneg q).trans bq
  have split := h.summable.sum_add_tsum_nat_add N
  rw [h.tsum_eq] at split
  rw [show L-(∑ j ∈ Finset.range N,oddTerm x q j)=∑' j : ℕ,oddTerm x q (j+N) by linarith only [split]]
  have major := (hasSum_geometric_of_lt_one b0 b1).mul_left (a*b^N)
  have bound (j : ℕ) : ‖oddTerm x q (j+N)‖ ≤ a*b^N*b^j := by
    rw [oddTerm,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (2*(j+N)+1) : (0:ℝ)≤_)]
    refine (div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left 1 (2*(j+N)))).trans ?_
    have pw := pow_le_pow_left₀ (abs_nonneg q) bq (j+N)
    calc
      |x| * |q| ^ (j+N) ≤ a*b^(j+N) := mul_le_mul ax pw (by positivity) a0
      _ = a*b^N*b^j := by rw [pow_add]; ring
  have ss := Summable.of_nonneg_of_le (fun j => norm_nonneg (oddTerm x q (j+N))) bound major.summable
  exact (norm_tsum_le_tsum_norm ss).trans ((ss.tsum_le_tsum bound major.summable).trans_eq major.tsum_eq)

/-- Absolute truncation error in the two arctangent computations in π. -/
theorem atan_tail_one_unit {x : ℝ} (hx : |x|≤1/5) :
    |Real.arctan x-(∑ j ∈ Finset.range 96,oddTerm x (-(x^2)) j)| ≤ 1/(SPA.unit:ℝ) := by
  have h := Real.hasSum_arctan (lt_of_le_of_lt hx (by norm_num : (1/5:ℝ)<1))
  have hs : HasSum (oddTerm x (-(x^2))) (Real.arctan x) := h.congr_fun fun j => by
    unfold oddTerm; rw [pow_add,pow_one,pow_mul,show -(x^2)=(-1)*x^2 by ring,mul_pow]; ring
  have hq : |-(x^2)|≤(1/5:ℝ)^2 := by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  refine (odd_tail hs hx hq (by norm_num) 96).trans ?_
  norm_num [SPA.unit,SPA.bits]

/-- Absolute truncation error for the logarithm about its Cayley variable. -/
theorem log_tail_one_unit {x : ℝ} (hx : |x|≤1/2) :
    |(Real.log (1+x)-Real.log (1-x))-2*(∑ j ∈ Finset.range 200,oddTerm x (x^2) j)| ≤ 1/(SPA.unit:ℝ) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one (lt_of_le_of_lt hx (by norm_num : (1/2:ℝ)<1))).mul_left (1/2:ℝ)
  have hs : HasSum (oddTerm x (x^2)) ((1/2)*(Real.log (1+x)-Real.log (1-x))) := h.congr_fun fun j => by
    unfold oddTerm; push_cast; rw [pow_add,pow_one,pow_mul]; ring
  have hq : |x^2|≤(1/2:ℝ)^2 := by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have b := mul_le_mul_of_nonneg_left (odd_tail hs hx hq (by norm_num) 200) (by norm_num : (0:ℝ)≤2)
  rw [show (Real.log (1+x)-Real.log (1-x))-2*(∑ j ∈ Finset.range 200,oddTerm x (x^2) j)=
      2*((1/2)*(Real.log (1+x)-Real.log (1-x))-(∑ j ∈ Finset.range 200,oddTerm x (x^2) j)) by ring,
    abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  refine b.trans ?_; norm_num [SPA.unit,SPA.bits]

theorem exp_tail_one_unit {x : ℝ} (x0 : 0≤x) (x1 : x≤1/32) :
    0≤Real.exp x-∑ j ∈ Finset.range 57,x^j/(j.factorial:ℝ) ∧
    Real.exp x-∑ j ∈ Finset.range 57,x^j/(j.factorial:ℝ)≤1/(SPA.unit:ℝ) := by
  have hs := Real.exp_bound' x0 (x1.trans (by norm_num)) (n:=57) (by decide)
  have cap := pow_le_pow_left₀ x0 x1 57
  constructor
  · exact sub_nonneg.mpr (Real.sum_le_exp_of_nonneg x0 57)
  · have l : x^57*58/(Nat.factorial 57*57:ℝ) ≤
        (1/32:ℝ)^57*(58:ℝ)/(Nat.factorial 57*57:ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap (by norm_num : (0:ℝ)≤58)) (by positivity)
    have small : (1/32:ℝ)^57*(58:ℝ)/(Nat.factorial 57*57:ℝ)≤1/(SPA.unit:ℝ) := by norm_num [SPA.unit,SPA.bits,Nat.factorial]
    norm_num only [Nat.cast_ofNat,show (57:ℝ)+1=58 by norm_num] at hs
    linarith only [hs,l,small]

end SPA.I
