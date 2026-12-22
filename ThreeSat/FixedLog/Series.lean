module
public import SatCalc.Log
import all SatCalc.Log
public import ThreeSat.Quadrature.Rule
import all ThreeSat.Quadrature.Rule
@[expose] public section


/-! Rounding analysis for the odd-power logarithm series.
All errors up to the final normalization are in integer units. -/
open Set Filter Finset Real
open scoped Classical Topology

namespace ThreeSat.FixedLog

open ThreeSat.Quadrature


noncomputable def term (t : ℝ) (i : ℕ) := 2 * (1 / (2*(i:ℝ)+1)) * t^(2*i+1)

theorem prec_pos : 0 < prec := by norm_num [prec]
theorem prec_real : (0:ℝ) < prec := by exact_mod_cast prec_pos

variable {a b : ℤ} {t : ℝ}

theorem first_error (hb : 0 < b) (ht : t = (a:ℝ)/b) (hz : t ∈ Icc (0:ℝ) (1/3)) (n : ℕ) :
    |(prec:ℝ)*2*t^(2*n+1) - (series a b n).1| ≤ 2 := by
  induction n with
  | zero =>
    have hh := ediv_bound (2*prec*a) b hb
    simp only [series,Nat.mul_zero,Nat.zero_add,pow_one,ht]
    push_cast at hh
    rw [show (prec:ℝ)*2*((a:ℝ)/b) = 2*prec*a/b by ring]
    exact hh.trans (by norm_num)
  | succ n ih =>
    let v := (series a b n).1
    have hh := ediv_bound (v*(a*a)) (b*b) (mul_pos hb hb)
    push_cast at hh
    rw [show (v:ℝ)*((a:ℝ)*a)/(b*b) = v*t^2 by rw [ht]; ring] at hh
    have ht2 : t^2 ≤ 1/2 := by nlinarith [hz.1,hz.2]
    have h := mul_le_mul ih ht2 (sq_nonneg t) (by norm_num)
    rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,sub_mul,mul_assoc _ (t^_) _,← pow_add] at h
    rw [show 2*n+1+2 = 2*(n+1)+1 by omega] at h
    exact (abs_sub_le _ (v*t^2) _).trans ((add_le_add h hh).trans (by norm_num))

theorem summand_error (hb : 0 < b) (ht : t = (a:ℝ)/b) (hz : t ∈ Icc (0:ℝ) (1/3)) (n : ℕ) :
    |(prec:ℝ)*term t n - ↑((series a b n).1 / (2*(n:ℤ)+1))| ≤ 3 := by
  have he := first_error hb ht hz n
  let v := (series a b n).1
  have hh := ediv_bound v (2*(n:ℤ)+1) (by omega)
  push_cast at hh
  have hd : (1:ℝ) ≤ 2*n+1 := by simp
  have hx := (div_le_self (abs_nonneg _) hd).trans he
  rw [← abs_of_nonneg (zero_le_one.trans hd),← abs_div,sub_div] at hx
  rw [term,show (prec:ℝ)*(2*(1/(2*(n:ℝ)+1))*t^(2*n+1)) =
    prec*2*t^(2*n+1)/(2*(n:ℝ)+1) by ring]
  exact (abs_sub_le _ ((v:ℝ)/(2*(n:ℝ)+1)) _).trans ((add_le_add hx hh).trans (by norm_num))

theorem series_error (hb : 0 < b) (ht : t = (a:ℝ)/b) (hz : t ∈ Icc (0:ℝ) (1/3)) (n : ℕ) :
    |(prec:ℝ)*(∑ i ∈ range n, term t i) - (series a b n).2| ≤ 3*n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ,mul_add,series,Int.cast_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add ih (summand_error hb ht hz n)).trans (by
      push_cast; linarith))

theorem tail (hz : t ∈ Icc (0:ℝ) (1/3)) (n : ℕ) :
    |(log (1+t)-log (1-t))-(∑ i ∈ range n,term t i)| ≤ 4*(1/3:ℝ)^(2*n+1) := by
  have ha : HasSum (term t) (log (1+t)-log (1-t)) :=
    hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_nonneg hz.1]; linarith [hz.2])
  have hs := (hasSum_nat_add_iff' n).mpr ha
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (2*(1/3:ℝ)^(2*n+1))
  have he := hs.norm_le_of_bounded hg (fun i => by
    rw [Real.norm_eq_abs,term,abs_of_nonneg (by have := hz.1; positivity)]
    rw [show 2*(i+n)+1 = 2*n+1+2*i by omega,pow_add,pow_mul,← mul_assoc]
    have ht2 : t^2 ≤ 1/2 := by nlinarith [hz.1,hz.2]
    refine mul_le_mul (mul_le_mul ?_ (pow_le_pow_left₀ hz.1 hz.2 _) (pow_nonneg hz.1 _)
        (by norm_num)) (pow_le_pow_left₀ (sq_nonneg _) ht2 _) (by positivity) (by positivity)
    exact mul_le_of_le_one_right (by norm_num) ((div_le_iff₀ (by positivity)).mpr (by simp; positivity)))
  rw [Real.norm_eq_abs] at he
  exact he.trans (le_of_eq (by ring))

end ThreeSat.FixedLog
