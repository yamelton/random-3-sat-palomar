module
public import SPAnalysis.SiteCopyBounds
import all SPAnalysis.SiteCopyBounds
public import SPAnalysis.MomentPoisson
import all SPAnalysis.MomentPoisson
public import Mathlib.Analysis.Complex.Asymptotics
@[expose] public section


noncomputable section
open MeasureTheory Filter Asymptotics
open scoped BigOperators Topology FourierTransform
namespace SurveyPropagation.Fourier

private def envelope (t : ℝ) := |t|^(-(2:ℝ))

private theorem density_decay (n : ℕ) {D : ℝ} (d : 0<D) :
    (fun t : ℝ => density (n+1) (t/D)) =O[cocompact ℝ] envelope := by
  have partial_decay (N : ℕ) : (fun t : ℝ => finiteMomentSpectrum 1 0 N (t/D)) =O[cocompact ℝ] envelope := by
    apply Complex.isBigO_ofReal_left.mp
    exact (grid_decay 1 0 0 N d).congr_left (fun t => by simp [modulatedGrid,phase])
  have delta := ((partial_decay (n+1)).sub (partial_decay n)).const_mul_left (-8/((n:ℝ)+1))
  refine delta.congr_left (fun t => ?_)
  rw [show finiteMomentSpectrum 1 0 (n+1) (t/D)=finiteMomentSpectrum 1 0 n (t/D)+
      1/4*continuousMomentMode 0 (n+1) (t/D) by simp [finiteMomentSpectrum,Finset.sum_range_succ]]
  simp only [add_sub_cancel_left,continuousMomentMode,Nat.succ_ne_zero,if_false,signedCoefficient]
  have eqn : (coefficient (node (n+1) (t/D)) 1).re= -((n:ℝ)+1)/2 := by
    simp [coefficient,node]; ring
  rw [eqn]; field_simp; ring

theorem density_samples_summable (n : ℕ) {D : ℝ} (d : 0<D) :
    Summable (fun j : ℤ => density (n+1) ((j:ℝ)/D)) :=
  summable_of_isBigO (Real.summable_abs_int_rpow (show (1:ℝ)<2 by norm_num))
    ((density_decay n d).comp_tendsto Int.tendsto_coe_cofinite)

theorem site_sample_decay (z V : ℝ) (N : ℕ) {D : ℝ} (d : 0<D) :
    (fun t : ℝ => finiteSiteSpectrum z V N (t/D)) =O[cocompact ℝ] (fun t : ℝ => |t|^(-(2:ℝ))) := by
  have zero : (fun t : ℝ => logSiteMode z (t/D)) =O[cocompact ℝ] envelope := by
    refine (isBigO_of_le _ (g:=fun t : ℝ => z^2*density 2 (t/D)) (fun t => ?_)).trans
      ((density_decay 1 d).const_mul_left _)
    change ‖logSiteMode z (t/D)‖ ≤ ‖z^2*density 2 (t/D)‖
    rw [logSiteMode,norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (density_nonneg ..),
      Real.norm_of_nonneg (sq_nonneg z),Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) (density_nonneg ..))]
    rw [mul_comm (z^2)]
    exact mul_le_of_le_one_right (mul_nonneg (density_nonneg ..) (sq_nonneg z))
      ((sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _))
  have pos (j : ℕ) : (fun t : ℝ => density (j+1) (t/D)*Real.cos ((t/D)*z)) =O[cocompact ℝ] envelope := by
    refine (isBigO_of_le _ (g:=fun t : ℝ => density (j+1) (t/D)) (fun t => ?_)).trans (density_decay j d)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have s := IsBigO.sum (s:=Finset.range N) (fun j _ => (pos j).const_mul_left (V^(j+1)))
  exact ((zero.add s).const_mul_left (1/4:ℝ)).congr_left (fun t => by rw [finite_site_modes]; simp only [Finset.sum_apply,Pi.add_apply,Pi.mul_apply]; ring)

/-- The complete frequency mesh for the site cost, including the
regularized zero frequency and the translated logarithmic mode. -/
theorem site_poisson_sum {V D : ℝ} (v0 : 0≤V) (v1 : V≤1) (d : 0<D) (z : ℝ) (N : ℕ) :
    (∑' j : ℤ, finiteSiteSpectrum z V N ((j:ℝ)/D))/D =
      ∑' j : ℤ, siteSpatialCopy z V N (2*Real.pi*D*j) := by
  let f (t : ℝ) : ℂ := finiteSiteSpectrum z V N (t/D)
  let K (j : ℤ) := siteSpatialCopy z V N (2*Real.pi*D*j)
  have fc : Continuous f := Complex.continuous_ofReal.comp ((site_spectrum_continuous z V N).comp (continuous_id.div_const D))
  have fcplx : f=modulatedGrid (finiteSiteSpectrum z V N) D 0 := by funext t; simp [f,modulatedGrid,phase]
  have hs : Summable K := (site_spatial_copies v0 v1 (P:=2*Real.pi*D) (by positivity) N z).1
  have hn : Summable fun j : ℤ => K (-j) := hs.comp_injective (Equiv.neg ℤ).injective
  have tf (j : ℤ) : 𝓕 f (j:ℝ)=(D:ℂ)*(K (-j):ℂ) := by
    rw [fcplx,grid_transform _ (site_spectrum_integrable_in_field z V N) (site_spectrum_even z V N) d,site_cosine_transform]
    simp [K]
  have ts : Summable fun j : ℤ => 𝓕 f (j:ℝ) := by simp_rw [tf]; exact (Complex.ofRealCLM.summable hn).mul_left _
  have decay := Complex.isBigO_ofReal_left.mpr (site_sample_decay z V N d)
  have p := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable fc
    (show (1:ℝ)<2 by norm_num) decay ts 0
  have reindex : (∑' j : ℤ, K (-j))=∑' j, K j := (Equiv.neg ℤ).tsum_eq K
  simp only [zero_add,QuotientAddGroup.mk_zero,fourier_eval_zero,mul_one,tf,f,tsum_mul_left,
    ←Complex.ofReal_tsum,reindex,←Complex.ofReal_mul,Complex.ofReal_inj] at p
  exact (div_eq_iff d.ne').mpr (p.trans (mul_comm _ _))

theorem site_mesh_copy_error {V D : ℝ} (v0 : 0≤V) (v1 : V≤1) (d : 0<D) (z : ℝ) (N : ℕ) :
    |(∑' j : ℤ, finiteSiteSpectrum z V N ((j:ℝ)/D))/D-siteSpatialCopy z V N 0| ≤
      10*Real.cosh z/(Real.exp (Real.pi*D)-1) := by
  rw [site_poisson_sum v0 v1 d]
  simpa only [show 2*Real.pi*D/2=Real.pi*D by ring] using
    (site_spatial_copies v0 v1 (P:=2*Real.pi*D) (by positivity) N z).2

end SurveyPropagation.Fourier
