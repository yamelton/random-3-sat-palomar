module
public import SPAnalysis.SpatialTransform
import all SPAnalysis.SpatialTransform
public import SPAnalysis.FourierUpdates
import all SPAnalysis.FourierUpdates
public import SPAnalysis.FrequencyTail
import all SPAnalysis.FrequencyTail
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology
namespace SurveyPropagation.Fourier

theorem moment_mode_continuous (r n : ℕ) : Continuous (continuousMomentMode r n) := by
  by_cases h : n=0
  · subst n; unfold continuousMomentMode; simp only [if_true]
    exact continuous_const.mul ((zeroPolynomials r).1.continuous.mul (density_continuous 2 (by decide)))
  · unfold continuousMomentMode; simp only [h,if_false,signedCoefficient]
    exact (density_continuous n (Nat.pos_of_ne_zero h)).mul (Complex.continuous_re.comp (coef_cont (r+1) n))

theorem mode_value {t : ℝ} (ht : t≠0) (r n : ℕ) :
    continuousMomentMode r n t = signedCoefficient r (n,t) := by
  by_cases h : n=0
  · subst n
    have nz : node 0 t ≠ 0 := by intro e; exact ht (by simpa [node] using congrArg Complex.im e)
    have step := density_step 0 t nz
    norm_num at step
    simp only [continuousMomentMode,if_true,signedCoefficient,zero_coefficient]
    rw [step]; ring
  · simp [continuousMomentMode,h]

theorem moment_mode_even (r n : ℕ) (t : ℝ) : continuousMomentMode r n (-t)=continuousMomentMode r n t := by
  by_cases zero : t=0
  · simp [zero]
  · rw [mode_value (neg_ne_zero.mpr zero),mode_value zero,signed_even]

theorem spectrum_continuous (V : ℝ) (r N : ℕ) : Continuous (finiteMomentSpectrum V r N) :=
  continuous_finset_sum _ (fun i _ => continuous_const.mul (moment_mode_continuous r i))

theorem spectrum_integrable (V : ℝ) (r N : ℕ) : Integrable (finiteMomentSpectrum V r N) :=
  integrable_finset_sum _ (fun i _ => (moment_mode_integrable r i).const_mul _)

theorem spectrum_even (V : ℝ) (r N : ℕ) (t : ℝ) :
    finiteMomentSpectrum V r N (-t)=finiteMomentSpectrum V r N t := by
  simp only [finiteMomentSpectrum,moment_mode_even]

private theorem mode_decay (r n : ℕ) {t : ℝ} (ht : 1≤t) (hn : 2*(n:ℝ)^2≤t^2) :
    |continuousMomentMode r n t| ≤ (9*(3/2:ℝ)^n*((n+1).factorial:ℝ))/t^2 := by
  have tp := zero_lt_one.trans_le ht
  have fac : (0:ℝ)<(n.factorial:ℝ) := by positivity
  have ge : (1:ℝ)≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have bound := integrand_high_frequency ht n (r+1) hn
  rw [mode_value tp.ne',signedCoefficient,abs_mul,abs_of_nonneg (density_nonneg ..)]
  refine ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (density_nonneg ..)).trans bound).trans ?_
  have ex := (Real.pow_div_factorial_le_exp t tp.le (n+1)).trans
    (Real.exp_le_exp.mpr (show t≤Real.pi*t/2 by nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) tp.le,ht]))
  have q : Real.exp (-Real.pi*t/2) ≤ ((n+1).factorial:ℝ)/t^(n+1) := by
    rw [show -Real.pi*t/2= -(Real.pi*t/2) by ring,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    simpa [inv_div] using ex
  have drop : 9*(3*t/2)^n*Real.exp (-Real.pi*t/2)/(t*(n.factorial:ℝ)) ≤
      9*(3*t/2)^n*(((n+1).factorial:ℝ)/t^(n+1))/t :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left q (by positivity)) tp
      (by simpa using mul_le_mul_of_nonneg_left ge tp.le)
  refine drop.trans_eq ?_
  rw [show 3*t/2=(3/2)*t by ring,mul_pow,pow_succ]
  field_simp [tp.ne']

def decayConstant (V : ℝ) (r N : ℕ) :=
  ∑ n ∈ Finset.range (N+1), |((r:ℝ)+1)/4*V^n| * (9*(3/2:ℝ)^n*((n+1).factorial:ℝ))

theorem spectrum_quadratic_tail (V : ℝ) (r N : ℕ) {t : ℝ} (h : 2*(N:ℝ)+1≤|t|) :
    |finiteMomentSpectrum V r N t| ≤ decayConstant V r N / |t|^2 := by
  have pos : 1 ≤ |t| := by linarith only [h,Nat.cast_nonneg (α:=ℝ) N]
  have sym : finiteMomentSpectrum V r N t=finiteMomentSpectrum V r N |t| := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,spectrum_even]
  rw [sym]; unfold finiteMomentSpectrum decayConstant
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum; intro n hi
  have hN : (n:ℝ)≤N := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have small : 2*(n:ℝ)^2≤|t|^2 := by
    have sq := mul_self_le_mul_self (show 0≤2*(n:ℝ) by positivity) (show 2*(n:ℝ)≤|t| by linarith)
    nlinarith only [sq,sq_nonneg (n:ℝ)]
  rw [abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mode_decay r n pos small) (abs_nonneg _)

end SurveyPropagation.Fourier
