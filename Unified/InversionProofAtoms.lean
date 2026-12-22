module
public import Unified.InversionProofConvolution
import all Unified.InversionProofConvolution
public import Unified.InversionProofProduct
import all Unified.InversionProofProduct
@[expose] public section

/-! Compute all nonsingular mode integrals, uniformly in the degree.
The frequency distribution is the convolution constructed above. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def mid (a b : ℝ) := Real.exp ((Real.log a + Real.log b)/2)
def gap (a b : ℝ) := Real.log a - Real.log b
def phase (x s : ℝ) := cexp (↑x * ↑s * I)

@[fun_prop] theorem phase_cont (x : ℝ) : Continuous (phase x) := by
  unfold phase; fun_prop

theorem phase_norm (x s : ℝ) : ‖phase x s‖ = 1 := by
  rw [phase,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem phase_int (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (phase x) μ :=
  (integrable_const 1).mono' (phase_cont x).aestronglyMeasurable
    (Eventually.of_forall fun s => (phase_norm x s).le)

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

theorem mid_pos (a b : ℝ) : 0 < mid a b := Real.exp_pos _

include ha hb

theorem mid_sq : mid a b ^ 2 = a*b := by
  rw [mid,sq,← Real.exp_add,add_halves,Real.exp_add,Real.exp_log ha,Real.exp_log hb]

theorem phi_gap : phi (gap a b) = mid a b / (a+b) := by
  rw [phi,gap,Real.exp_sub (Real.log a),Real.exp_log ha,Real.exp_log hb]
  have h : Real.exp ((Real.log a-Real.log b)/2) * b = mid a b := by
    conv_lhs => rhs; rw [← Real.exp_log hb]
    rw [← Real.exp_add,mid]
    congr 1
    ring
  rw [← h]
  field_simp

theorem atom_common (u s : ℝ) :
    atom ((u:ℂ)+↑s*I) a b =
      ↑(Real.exp ((Real.log a + Real.log b)*u)) * phase (gap a b) s := by
  have ea : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have eb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold atom phase gap
  rw [Complex.cpow_def_of_ne_zero ea,Complex.cpow_def_of_ne_zero eb,
    ← Complex.ofReal_log ha.le,← Complex.ofReal_log hb.le,← Complex.exp_conj,
    ← Complex.exp_add,Complex.ofReal_exp,← Complex.exp_add]
  simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem base_phase (k : ℕ) (s : ℝ) :
    base a b (k,s) = ↑(mid a b ^ k / mid a b) * phase (gap a b) s := by
  have h : exponentB k s = ↑(((k:ℝ)-1)/2) + ↑s*I := by unfold exponentB; push_cast; rfl
  change atom (exponentB k s) _ _ = _
  rw [h,atom_common ha hb,mid,← Real.exp_nat_mul,← Real.exp_sub]
  congr 4
  ring

theorem post_phase (j : ℕ) (s : ℝ) :
    atom (exponentA j s) a b = ↑(mid a b ^ (j+1)) * phase (gap a b) s := by
  have h : exponentA j s = ↑(((j:ℝ)+1)/2) + ↑s*I := by unfold exponentA; push_cast; rfl
  rw [h,atom_common ha hb,mid,← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

theorem base_piece (k : ℕ) :
    (∫ s, base a b (k,s) ∂freq k) = ↑((a*b/(a+b))^k / (a+b)) := by
  have t := freq_char k (gap a b)
  rw [charFun_apply_real,phi_gap ha hb] at t
  simp_rw [base_phase ha hb,phase]
  rw [integral_const_mul,t,← Complex.ofReal_pow,← Complex.ofReal_mul]
  congr 1
  rw [← mid_sq ha hb,div_pow,div_pow,sq,pow_succ,pow_succ,mul_pow]
  have m := mid_pos a b
  field_simp

theorem post_piece (k : ℕ) :
    (∫ s, atom (exponentA (k+2) s) a b ∂freq k) =
      ↑((a+b)*(a*b/(a+b))^(k+2)) := by
  have t := freq_char k (gap a b)
  rw [charFun_apply_real,phi_gap ha hb] at t
  simp_rw [post_phase ha hb,phase]
  rw [integral_const_mul,t,← Complex.ofReal_pow,← Complex.ofReal_mul]
  congr 1
  rw [← mid_sq ha hb,div_pow,div_pow,pow_add _ (k+1) 1,sq (mid a b),mul_pow]
  have m := mid_pos a b
  simp only [pow_succ]
  field_simp

end Stationarity.PoissonMix.Inversion
