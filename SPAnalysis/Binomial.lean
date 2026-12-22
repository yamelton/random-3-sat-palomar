module
public import SPAnalysis.Kernels
import all SPAnalysis.Kernels
public import SPAnalysis.Inverse
import all SPAnalysis.Inverse
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section


noncomputable section
open MeasureTheory Complex Set Filter
open scoped BigOperators Topology

namespace SurveyPropagation.Fourier

theorem in_slit {v : ℂ} (hv : v ∈ Metric.ball 0 1) : 1-v ∈ slitPlane := by
  left
  change 0 < (1:ℂ).re-v.re
  have hn := mem_ball_zero_iff.mp hv
  linarith [Complex.re_le_norm v, Complex.one_re]

theorem taylor_derivative (z : ℂ) (n : ℕ) {v : ℂ} (hv : v ∈ Metric.ball 0 1) :
    iteratedDeriv n (fun u : ℂ => (1-u)^z) v =
      coefficient z n * n.factorial * (1-v)^(z-(n:ℂ)) := by
  induction n generalizing v with
  | zero => simp [coefficient]
  | succ n ih =>
    have localEq : iteratedDeriv n (fun u : ℂ => (1-u)^z) =ᶠ[𝓝 v]
        fun u : ℂ => coefficient z n * n.factorial * (1-u)^(z-(n:ℂ)) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hv) fun u hu => ih hu
    have diff := (((hasDerivAt_id v).const_sub 1).cpow_const (c := z-(n:ℂ)) (in_slit hv)).const_mul
      (coefficient z n * n.factorial)
    simp only [id_eq] at diff
    rw [iteratedDeriv_succ, localEq.deriv_eq, diff.deriv, coefficient, Nat.factorial_succ]
    push_cast
    rw [show z-((n:ℂ)+1)=z-(n:ℂ)-1 by ring]
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn]
    ring

/-- The recurrence used by the checker is the Taylor series of the actual
complex warning transform on each point of the full message space. -/
theorem binomial_mark (z : ℂ) (r : Message) :
    HasSum (fun h : ℕ => coefficient z h*((r:ℝ):ℂ)^h) (mark z r) := by
  have diff : DifferentiableOn ℂ (fun u : ℂ => (1-u)^z) (Metric.ball 0 1) := by
    intro u hu
    exact (((hasDerivAt_id u).const_sub 1).cpow_const (c := z) (in_slit hu)).differentiableAt.differentiableWithinAt
  have hr : ((r:ℝ):ℂ) ∈ Metric.ball 0 1 := by simpa [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg r.2.1] using r.2.2
  have h := Complex.hasSum_taylorSeries_on_ball diff hr
  have hval : ((1:ℂ)-(r:ℝ))^z = mark z r := by
    have hh := sub_pos.mpr r.2.2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'),
      ← Complex.ofReal_log hh.le]
    unfold mark
    rw [mul_comm]
  rw [hval] at h
  apply h.congr_fun
  intro n
  rw [taylor_derivative _ _ (Metric.mem_ball_self (by norm_num))]
  simp only [sub_zero, one_cpow, mul_one, smul_eq_mul]
  have hh : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hh]

private theorem mark_integral_coeff (w : Law) (z : ℂ) (h : ℕ) :
    (∫ r : Message, coefficient z h * ((r:ℝ):ℂ)^h ∂(w : Measure Message)) =
      coefficient z h * (moment w h : ℂ) := by
  simp_rw [← Complex.ofReal_pow]
  rw [integral_const_mul, integral_complex_ofReal]
  rfl

private theorem mark_integral_norm (w : Law) (z : ℂ) (h : ℕ) :
    (∫ r : Message, ‖coefficient z h * ((r:ℝ):ℂ)^h‖ ∂(w : Measure Message)) =
      ‖coefficient z h‖ * moment w h := by
  have hpos (r : Message) : |(r:ℝ)| = (r:ℝ) := abs_of_nonneg r.2.1
  simp_rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,hpos]
  rw [integral_const_mul]
  rfl

theorem expected_binomial (w : Law) (hi : finiteInverse w) {n H : ℕ} {t : ℝ}
    (hb : ((n:ℝ)/2)^2+t^2 ≤ 2*H*((n:ℝ)/2+1)+1) :
    HasSum (fun h : ℕ => coefficient (node n t) h * (moment w h:ℂ))
      (∫ r, mark (node n t) r ∂(w : Measure Message)) := by
  let z := node n t
  let F (h : ℕ) (r : Message) := coefficient z h*((r:ℝ):ℂ)^h
  have fi (h : ℕ) : Integrable (F h) (w : Measure Message) := by
    change Integrable (fun r : Message => coefficient z h*((r:ℝ):ℂ)^h) _
    simp_rw [← Complex.ofReal_pow]
    exact (integrable_monomial w h).ofReal.const_mul _
  have pos (h : ℕ) : 0 ≤ moment w h := integral_nonneg fun r => pow_nonneg r.2.1 h
  have hs : Summable (fun h => ‖coefficient z h‖ * moment w h) := by
    apply (summable_nat_add_iff H).mp
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (pos (j+H)))
      (f := fun j => ‖coefficient z H‖ * moment w (j+H))
    · intro j
      exact mul_le_mul_of_nonneg_right (coefficient_tail (by omega) hb) (pos _)
    · exact ((summable_nat_add_iff H).mpr (hasSum_moments w hi).summable).mul_left _
  have he := hasSum_integral_of_summable_integral_norm fi (show Summable (fun i => ∫ r, ‖F i r‖ ∂(w : Measure Message)) by simpa only [F, mark_integral_norm] using hs)
  simp only [F, mark_integral_coeff, (binomial_mark z _).tsum_eq] at he
  exact he

/-- Absolute error of the finite polynomial for the warning transform of
k-1 independent SP messages. It applies to complex and real parts alike. -/
theorem finite_transform_error (e n H : ℕ) (t : ℝ) (x : Law) (hi : finiteInverse x)
    (hb : ((n:ℝ)/2)^2+t^2 ≤ 2*H*((n:ℝ)/2+1)+1) :
    ‖(∫ r, mark (node n t) r ∂(productLaw (e+2) (by omega) x : Measure Message)) -
      ∑ h ∈ Finset.range (H+1), coefficient (node n t) h*((moment x h)^(e+2):ℝ)‖ ≤
        ‖coefficient (node n t) H‖*((moment x H)^(e+1)/2*
          (inverseMoment x-∑ h ∈ Finset.range (H+1), moment x h)) := by
  let z := node n t
  let w := productLaw (e+2) (by omega) x
  let term (h : ℕ) : ℂ := coefficient z h*((moment x h)^(e+2):ℝ)
  have he := expected_binomial w (finiteInverse_productLaw (e+2) (by omega) x hi) hb
  have hf : HasSum term (∫ r, mark z r ∂(w : Measure Message)) := by simpa only [term,w,productLaw_moment] using he
  have tail := (hasSum_nat_add_iff' (H+1)).mpr hf
  have pos (h : ℕ) : 0 ≤ moment x h := integral_nonneg fun r => pow_nonneg r.2.1 h
  have hp (j : ℕ) : ‖term (j+(H+1))‖ ≤ ‖coefficient z H‖*(moment x (j+(H+1)))^(e+2) := by
    unfold term
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (pos _) _)]
    exact mul_le_mul_of_nonneg_right (coefficient_tail (by omega) hb) (pow_nonneg (pos _) _)
  have warningSum := hasSum_moments w (finiteInverse_productLaw (e+2) (by omega) x hi)
  have hs : Summable (fun j : ℕ => (moment x (j+(H+1)))^(e+2)) := by
    simpa only [w,productLaw_moment] using (summable_nat_add_iff (H+1)).mpr warningSum.summable
  change ‖(∫ r, mark z r ∂(w : Measure Message)) - ∑ i ∈ Finset.range (H+1), term i‖ ≤ _
  rw [← tail.tsum_eq]
  calc _ ≤ ∑' j, ‖term (j+(H+1))‖ := norm_tsum_le_tsum_norm tail.summable.norm
       _ ≤ ∑' j, ‖coefficient z H‖*(moment x (j+(H+1)))^(e+2) :=
          tail.summable.norm.tsum_le_tsum hp (hs.mul_left _)
       _ ≤ _ := by
          rw [tsum_mul_left]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [show ∀ j : ℕ, j+(H+1)=H+j+1 from fun j => by omega] using power_tail x hi H e

end SurveyPropagation.Fourier
