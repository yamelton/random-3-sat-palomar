module
public import ThreeSat.Binomial.Series
import all ThreeSat.Binomial.Series
@[expose] public section


/-! Normalized remainders in the two binomial expansions. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

def rem (z : ℂ) (n : ℕ) (y : ℝ) :=
  ∑' k : ℕ, coeff z (k+n) * (y:ℂ)^k

theorem rem_summable (z : ℂ) (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    Summable (fun k : ℕ => coeff z (k+n) * (y:ℂ)^k) := by
  have he := (summable_nat_add_iff n).mpr (power_sum z (t := y) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.1]; exact hy.2)).summable
  refine (he.mul_right ((y:ℂ)^n)⁻¹).congr fun k => ?_
  have hn := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hy.1.ne')
  rw [pow_add,← mul_assoc,mul_inv_cancel_right₀ hn]

theorem rem_zero (z : ℂ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    rem z 0 y = wave z (1-y) := by
  simp only [rem,wave,Complex.ofReal_sub,Complex.ofReal_one,add_zero]
  exact (power_sum z (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.1]; exact hy.2)).tsum_eq

theorem rem_step (z : ℂ) (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    (y:ℂ)⁻¹*(rem z n y - coeff z n) = rem z (n+1) y := by
  rw [rem,(rem_summable z n hy).tsum_eq_zero_add,zero_add,pow_zero,mul_one,
    add_sub_cancel_left,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hn := Complex.ofReal_ne_zero.mpr hy.1.ne'
  rw [pow_succ,← mul_assoc,show k+1+n=k+(n+1) by omega]
  field_simp

def t (i : ℕ) := 1/((i:ℝ)+1+1)
theorem t_small (i : ℕ) : t i ≤ 1/2 := by
  unfold t
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) i)])
theorem t_mem (i : ℕ) : t i ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold t; positivity,(t_small i).trans_lt (by norm_num)⟩
theorem t_lim : Tendsto t atTop (𝓝 0) := by
  simpa only [t,Nat.cast_succ,Function.comp_def] using!
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

theorem rem_lim (z : ℂ) (n : ℕ) :
    Tendsto (fun i => rem z n (t i)) atTop (𝓝 (coeff z n)) := by
  let f (i k : ℕ) := coeff z (k+n) * (t i:ℂ)^k
  let g (k : ℕ) := coeff z (k+n) * (0:ℂ)^k
  have he : ∑' k, g k = coeff z n := by
    rw [tsum_eq_single 0 (fun k hk => by simp [g,zero_pow hk])]
    simp [g]
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (f := f)
    (rem_summable z n (y := 1/2) (by constructor <;> norm_num)).norm
  · intro k
    simpa only [Complex.ofReal_zero] using!
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp t_lim).pow k).const_mul
        (coeff z (k+n))
  refine Eventually.of_forall fun i k => ?_
  unfold f
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (t_mem i).1,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (t_mem i).1.le (t_small i) _) (norm_nonneg _)
end ThreeSat.Binomial
