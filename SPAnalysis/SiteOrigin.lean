module
public import SPAnalysis.SitePoisson
import all SPAnalysis.SitePoisson
public import SPAnalysis.ExpectedSite
import all SPAnalysis.ExpectedSite
@[expose] public section


noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace SurveyPropagation.Fourier

/-- The continuously extended spectrum that the site quadrature samples. -/
def siteLogNode (ρ : ℝ≥0) (w : Law) (t : ℝ) :=
  if t=0 then -(2*(ρ:ℝ))*(∫ p, (logCost p)^2 ∂(w : Measure Message))/Real.pi
  else siteSpectrum ρ w 0 t

theorem log_site_major (z t : ℝ) : |logSiteMode z t| ≤ density 2 t*z^2 := by
  rw [logSiteMode,abs_mul,abs_mul,abs_neg,abs_of_nonneg (density_nonneg ..),abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (mul_nonneg (density_nonneg ..) (sq_nonneg _))
    ((sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _))

theorem log_site_expectation (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (t : ℝ) :
    let μ := (Response.pairLaw ρ w : Measure Pair)
    Integrable (fun a => logSiteMode (fieldDifference a) t) μ ∧
    (∫ a, logSiteMode (fieldDifference a) t ∂μ)=siteLogNode ρ w t := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let Z := fieldDifference
  let G (s : ℝ) (a : Pair) := logSiteMode (Z a) s
  let S (s : ℝ) (a : Pair) := (Z a)^2*(Real.sinc (s*Z a/2))^2
  have zi : Integrable (fun a => (Z a)^2) μ := field_square_int ρ w hw
  have si (s : ℝ) : Measurable (S s) := by
    unfold S Z fieldDifference; fun_prop
  have prod (s : ℝ) (a : Pair) : G s a=(-density 2 s)*S s a := by dsimp [G,S,logSiteMode]; ring
  have bound (s : ℝ) (a : Pair) : ‖S s a‖ ≤ (Z a)^2 := by
    dsimp only [S]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _))
  have gi (s : ℝ) : Integrable (G s) μ := by
    simp_rw [funext (prod s)]
    exact (zi.mono' (si s).aestronglyMeasurable (ae_of_all μ (bound s))).const_mul _
  have off (s : ℝ) (nz : s≠0) : (∫ a, G s a ∂μ)=siteSpectrum ρ w 0 s := by
    rw [←averaged_integrand]
    apply integral_congr_ae; apply ae_of_all; intro a
    rw [show G s a=logSiteMode (Z a) s from rfl,log_site_regular _ nz]
    simp only [modeIntegrand,character,pair_mode_real,Z,pow_zero,one_mul,if_true]
  refine ⟨gi t,?_⟩
  change (∫ a, G t a ∂μ)=siteLogNode ρ w t
  by_cases nz : t=0
  · subst t
    have limitS : Tendsto (fun s => ∫ a, S s a ∂μ) (𝓝 0) (𝓝 (∫ a, S 0 a ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun a => (Z a)^2)
        (Eventually.of_forall fun s => (si s).aestronglyMeasurable)
        (Eventually.of_forall fun s => ae_of_all μ (bound s)) zi ?_
      apply ae_of_all; intro a
      exact (show Continuous (fun s => S s a) by unfold S; fun_prop).continuousAt
    have limitG : Tendsto (fun s => ∫ a, G s a ∂μ) (𝓝 0) (𝓝 (∫ a, G 0 a ∂μ)) := by
      simp_rw [prod,integral_const_mul]; exact ((density_continuous 2 (by decide)).neg.continuousAt).mul limitS
    have eff : (fun s => ∫ a, G s a ∂μ) =ᶠ[𝓝[≠] 0] siteSpectrum ρ w 0 := by
      filter_upwards [self_mem_nhdsWithin] with s h; exact off s h
    simpa only [siteLogNode,if_true] using
      tendsto_nhds_unique ((limitG.mono_left nhdsWithin_le_nhds).congr' eff) (zero_site_node ρ w hw)
  · simpa only [siteLogNode,if_neg nz] using off t nz

end SurveyPropagation.Fourier
