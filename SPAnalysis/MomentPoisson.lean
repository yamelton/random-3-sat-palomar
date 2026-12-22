module
public import SPAnalysis.MeshPoisson
import all SPAnalysis.MeshPoisson
public import SPAnalysis.SpectrumDecay
import all SPAnalysis.SpectrumDecay
@[expose] public section


noncomputable section
open MeasureTheory Filter Asymptotics
open scoped BigOperators FourierTransform Topology
namespace SurveyPropagation.Fourier

theorem grid_decay (V z : ℝ) (r N : ℕ) {D : ℝ} (d : 0<D) :
    modulatedGrid (finiteMomentSpectrum V r N) D z =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2:ℝ))) := by
  apply IsBigO.of_bound (decayConstant V r N * D^2)
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_ge_atTop (D*(2*(N:ℝ)+1))] with t ht
  rw [Real.norm_eq_abs] at ht
  have h : 2*(N:ℝ)+1≤|t/D| := by
    rw [abs_div,abs_of_pos d,le_div_iff₀ d]; linarith
  have tpos : 0 < |t| := lt_of_lt_of_le (by positivity) ht
  rw [modulatedGrid, norm_mul,phase, Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (spectrum_quadratic_tail V r N h).trans_eq ?_
  rw [abs_div,abs_of_pos d,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
    Real.rpow_neg (abs_nonneg t),Real.rpow_two,div_pow]
  field_simp [d.ne',tpos.ne']

theorem spectrum_samples (V : ℝ) (r N : ℕ) {D : ℝ} (d : 0<D) :
    Summable (fun j : ℤ => finiteMomentSpectrum V r N ((j:ℝ)/D)) := by
  have s : Summable (fun j : ℤ => modulatedGrid (finiteMomentSpectrum V r N) D 0 j) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (show (1:ℝ)<2 by norm_num))
      ((grid_decay V 0 r N d).comp_tendsto Int.tendsto_coe_cofinite)
  simpa [modulatedGrid,phase] using s

/-- The complete sampled spectral sum equals the periodization of the
truncated spatial moment, including the mesh origin. -/
theorem moment_poisson_sum {V D : ℝ} (v0 : 0≤V) (v1 : V≤1) (d : 0<D) (z : ℝ) (r N : ℕ) :
    (∑' n : ℤ, Real.cos (((n:ℝ)/D)*z)*finiteMomentSpectrum V r N ((n:ℝ)/D))/D =
      ∑' j : ℤ, truncatedSpatialMoment (z+2*Real.pi*D*j) V (r+1) N := by
  let f := modulatedGrid (finiteMomentSpectrum V r N) D z
  let h (j : ℤ) := truncatedSpatialMoment (z+2*Real.pi*D*j) V (r+1) N
  have fc : Continuous f := by
    unfold f modulatedGrid phase
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_id.div_const D).mul continuous_const)).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp ((spectrum_continuous V r N).comp (continuous_id.div_const D)))
  have hs : Summable h := (spatial_moment_copies v0 v1 (P:=2*Real.pi*D) (by positivity) (r+1) N (by omega) z).1
  have hn : Summable fun j : ℤ => h (-j) := hs.comp_injective (Equiv.neg ℤ).injective
  have eqn (j : ℤ) : 𝓕 f (j:ℝ) = (D:ℂ)*(h (-j):ℂ) := by
    rw [grid_transform _ (spectrum_integrable V r N) (spectrum_even V r N) d, spatial_cosine_transform]
    simp [h,sub_eq_add_neg]
  have fs : Summable fun j : ℤ => 𝓕 f (j:ℝ) := by
    simp_rw [eqn]; exact (Complex.ofRealCLM.summable hn).mul_left _
  have decay := grid_decay V z r N d
  have samples : Summable fun j : ℤ => f (j:ℝ) := summable_of_isBigO
    (Real.summable_abs_int_rpow (show (1:ℝ)<2 by norm_num)) (decay.comp_tendsto Int.tendsto_coe_cofinite)
  have poiss := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay_of_summable fc
    (show (1:ℝ)<2 by norm_num) decay fs 0
  simp only [zero_add,QuotientAddGroup.mk_zero,fourier_eval_zero,mul_one,eqn] at poiss
  have reindex : (∑' j : ℤ, h (-j))=∑' j, h j := (Equiv.neg ℤ).tsum_eq h
  rw [tsum_mul_left, ←Complex.ofReal_tsum, reindex] at poiss
  have realp := congrArg Complex.re poiss
  rw [Complex.re_tsum samples] at realp
  simp only [f,modulatedGrid,phase,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,add_zero,sub_zero,Complex.exp_re,Complex.I_re,Complex.I_im,mul_one,Real.exp_zero,one_mul] at realp
  exact (div_eq_iff d.ne').mpr (realp.trans (mul_comm _ _))

end SurveyPropagation.Fourier
