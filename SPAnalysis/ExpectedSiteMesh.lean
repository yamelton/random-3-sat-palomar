module
public import SPAnalysis.SiteOrigin
import all SPAnalysis.SiteOrigin
public import SPAnalysis.ExpectedMesh
import all SPAnalysis.ExpectedMesh
@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators NNReal Topology
namespace SurveyPropagation.Fourier

def fieldSiteCell (N : ℕ) (t : ℝ) (a : Pair) := finiteSiteSpectrum (fieldDifference a) (fieldAmplitude a.1 a.2) N t

def dampedSiteCell (ρ : ℝ≥0) (w : Law) (N : ℕ) (t : ℝ) :=
  (siteLogNode ρ w t+∑ j ∈ Finset.range N,siteSpectrum ρ w (j+1) t)/4

private def E (j : ℕ) (t : ℝ) (a : Pair) := density (j+1) t*character (j+1) t a

private theorem expand_cell (N : ℕ) (t : ℝ) (a : Pair) :
    fieldSiteCell N t a=(logSiteMode (fieldDifference a) t+∑ j ∈ Finset.range N,E j t a)/4 := by
  simp only [fieldSiteCell,finite_site_modes,E,character,pair_mode_real]; congr 2
  apply Finset.sum_congr rfl; intro j _; ring

private theorem e_bound (j : ℕ) (t : ℝ) (a : Pair) : |E j t a|≤density (j+1) t := by
  unfold E; rw [abs_mul,abs_of_nonneg (density_nonneg ..)]
  exact mul_le_of_le_one_right (density_nonneg ..) (char_bound _ _ _)

theorem expected_site_cell (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (N : ℕ) (t : ℝ) :
    let μ := (Response.pairLaw ρ w : Measure Pair)
    Integrable (fieldSiteCell N t) μ ∧ (∫ a, fieldSiteCell N t a ∂μ)=dampedSiteCell ρ w N t := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  have ei (j : ℕ) : Integrable (E j t) μ := by
    apply (integrable_const (μ:=μ) (density (j+1) t)).mono' (show Measurable (E j t) by
      change Measurable (fun a : Pair => E j t a)
      simp only [E,character,pair_mode_real,fieldAmplitude,fieldDifference]; fun_prop).aestronglyMeasurable
    exact ae_of_all μ (e_bound j t)
  have ev (j : ℕ) : (∫ a, E j t a ∂μ)=siteSpectrum ρ w (j+1) t := by
    simpa only [μ,E,modeIntegrand,if_neg (Nat.succ_ne_zero _),sub_zero] using averaged_integrand ρ w (j+1) t
  have l := log_site_expectation ρ w hw t
  have add := l.1.add (integrable_finset_sum (Finset.range N) (fun n _ => ei n))
  dsimp only
  rw [funext (expand_cell N t)]
  refine ⟨add.div_const _,?_⟩
  rw [integral_div,integral_add (f:=fun a => logSiteMode (fieldDifference a) t)
    (g:=fun a => ∑ j ∈ Finset.range N,E j t a) l.1 (integrable_finset_sum _ (fun n _ => ei n)),l.2,
     integral_finset_sum _ (fun n _ => ei n)]
  unfold dampedSiteCell
  congr 2; apply Finset.sum_congr rfl; intro j _; exact ev j

private def C (N : ℕ) (t s : ℝ) := (s*density 2 t+∑ j ∈ Finset.range N,density (j+1) t)/4

private theorem c_bound (N : ℕ) (t : ℝ) (a : Pair) :
    ‖fieldSiteCell N t a‖ ≤ C N t ((fieldDifference a)^2) := by
  rw [expand_cell,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (abs_add_le _ _).trans (add_le_add ((log_site_major _ _).trans_eq (mul_comm _ _))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => e_bound j t a))))

theorem site_sample_expectation (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (N : ℕ) {D : ℝ} (d : 0<D) :
    let μ := (Response.pairLaw ρ w : Measure Pair)
    let F (j : ℤ) := fieldSiteCell N ((j:ℝ)/D)
    Summable (fun j : ℤ => ∫ a, ‖F j a‖ ∂μ) ∧ Summable (fun j : ℤ => dampedSiteCell ρ w N ((j:ℝ)/D)) ∧
      (∫ a, (∑' j : ℤ, F j a)/D ∂μ)=(∑' j : ℤ, dampedSiteCell ρ w N ((j:ℝ)/D))/D := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let F (j : ℤ) := fieldSiteCell N ((j:ℝ)/D)
  let S (a : Pair) := (fieldDifference a)^2
  let m := ∫ a, S a ∂μ
  have si : Integrable S μ := field_square_int ρ w hw
  have fi (j : ℤ) : Integrable (F j) μ := (expected_site_cell ρ w hw N _).1
  have cs : Summable (fun j : ℤ => C N ((j:ℝ)/D) m) :=
    (((density_samples_summable 1 d).mul_left m).add (summable_sum (s:=Finset.range N)
      (fun n _ => density_samples_summable n d))).div_const _
  have major (t : ℝ) : (∫ a, C N t (S a) ∂μ)=C N t m := by
    unfold C m
    rw [integral_div,integral_add (f:=fun a => S a*density 2 t) (g:=fun _ => ∑ j ∈ Finset.range N,density (j+1) t)
      (si.mul_const _) (integrable_const _),integral_mul_const,integral_const,measureReal_univ_eq_one,one_smul]
  have u (j : ℤ) : (∫ a, ‖F j a‖ ∂μ) ≤ C N ((j:ℝ)/D) m := by
    rw [←major]
    exact integral_mono (fi j).norm (((si.mul_const _).add (integrable_const _)).div_const _) (c_bound N ((j:ℝ)/D))
  have s := Summable.of_nonneg_of_le (fun j => integral_nonneg fun a => norm_nonneg (F j a)) u cs
  have sum := hasSum_integral_of_summable_integral_norm fi s
  have term (j : ℤ) : (∫ a, F j a ∂μ)=dampedSiteCell ρ w N ((j:ℝ)/D) := (expected_site_cell ρ w hw N _).2
  dsimp only
  refine ⟨s,sum.summable.congr term,?_⟩
  change (∫ a, (∑' j : ℤ, F j a)/D ∂μ)=_
  rw [integral_div,←sum.tsum_eq,tsum_congr term]

end SurveyPropagation.Fourier
