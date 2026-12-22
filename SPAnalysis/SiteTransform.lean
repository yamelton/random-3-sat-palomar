module
public import SPAnalysis.SpatialCopies
import all SPAnalysis.SpatialCopies
public import SPAnalysis.SingularLimits
import all SPAnalysis.SingularLimits
@[expose] public section


noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace SurveyPropagation.Fourier

def logSiteMode (z t : ℝ) := -density 2 t*z^2*(Real.sinc (t*z/2))^2

theorem log_site_regular (z : ℝ) {t : ℝ} (ht : t≠0) :
    logSiteMode z t=density 0 t*(Real.cos (t*z)-1) := by
  rw [logSiteMode,sinc_cos,show density 2 t=(density 0 t*t^2)/2 by linarith only [recurrence0 t ht]]
  ring

theorem log_site_continuous (z : ℝ) : Continuous (logSiteMode z) := by
  unfold logSiteMode
  exact (((density_continuous 2 (by decide)).neg.mul continuous_const).mul
    ((Real.continuous_sinc.comp ((continuous_id.mul continuous_const).div_const _)).pow 2))

private def L (z t : ℝ) := density 0 t*(Real.cos (t*z)-1)
private def M (j : ℕ) (z t : ℝ) := density (j+1) t*Real.cos (t*z)

private theorem mi (j : ℕ) (z : ℝ) : Integrable (M j z) := by
  have di : Integrable (density (j+1)) := by simpa using weighted_density_integrable (j+1) 0 (by omega)
  apply di.mono' (((density_continuous _ (by omega)).mul (Real.continuous_cos.comp
    (continuous_id.mul continuous_const))).aestronglyMeasurable)
  filter_upwards [] with t
  change ‖density (j+1) t*Real.cos (t*z)‖ ≤ density (j+1) t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nonneg ..)]
  exact mul_le_of_le_one_right (density_nonneg ..) (Real.abs_cos_le_one _)

private theorem li (z : ℝ) : Integrable (L z) := zero_density_integrable z

private theorem product_cos (t u z : ℝ) :
    Real.cos (t*u)*Real.cos (t*z)=(Real.cos (t*(u+z))+Real.cos (t*(u-z)))/2 := by
  rw [mul_add,mul_sub,Real.cos_add,Real.cos_sub]; ring

def siteProfile (j : ℕ) (z : ℝ) := (2*Real.cosh (z/2))⁻¹^(j+1)/((j:ℝ)+1)

theorem site_positive_copy (j : ℕ) (z u : ℝ) :
    (∫ t : ℝ, Real.cos (t*u)*M j z t)=4*((siteProfile j (u+z)+siteProfile j (u-z))/2) := by
  have e (t : ℝ) : Real.cos (t*u)*M j z t=(M j (u+z) t+M j (u-z) t)/2 := by
    dsimp only [M]
    rw [show Real.cos (t*u)*(density (j+1) t*Real.cos (t*z))=
      density (j+1) t*(Real.cos (t*u)*Real.cos (t*z)) by ring,product_cos]; ring
  simp_rw [e,integral_div,integral_add (mi j _) (mi j _)]
  simp only [M,positive_density_reconstruction,siteProfile]; ring

theorem site_zero_copy (z u : ℝ) :
    (∫ t : ℝ, Real.cos (t*u)*logSiteMode z t)=
      4*((logCoshCost (u+z)+logCoshCost (u-z))/2-logCoshCost u) := by
  have e : (fun t : ℝ => Real.cos (t*u)*logSiteMode z t) =ᵐ[volume]
      fun t => (L (u+z) t+L (u-z) t)/2-L u t := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
    dsimp only [L]; rw [log_site_regular z ht]
    have h := congrArg (fun a : ℝ => density 0 t*a) (product_cos t u z)
    dsimp only at h; linarith only [h]
  rw [integral_congr_ae e,integral_sub (f:=fun t => (L (u+z) t+L (u-z) t)/2) (g:=L u)
    (((li _).add (li _)).div_const _) (li _),integral_div,
    integral_add (li _) (li _)]
  simp only [L,zero_density_reconstruction,logCoshCost]; ring

def finiteSiteSpectrum (z V : ℝ) (N : ℕ) (t : ℝ) :=
  (logSiteMode z t+∑ j ∈ Finset.range N,V^(j+1)*M j z t)/4

theorem finite_site_modes (z V : ℝ) (N : ℕ) (t : ℝ) :
    finiteSiteSpectrum z V N t=(logSiteMode z t+∑ j ∈ Finset.range N,
      V^(j+1)*(density (j+1) t*Real.cos (t*z)))/4 := rfl

theorem site_spectrum_continuous (z V : ℝ) (N : ℕ) : Continuous (finiteSiteSpectrum z V N) := by
  unfold finiteSiteSpectrum
  refine ((log_site_continuous z).add (continuous_finset_sum _ (fun j _ => ?_))).div_const _
  exact continuous_const.mul ((density_continuous _ (by omega)).mul (Real.continuous_cos.comp
    (continuous_id.mul continuous_const)))

theorem site_spectrum_integrable_in_field (z V : ℝ) (N : ℕ) : Integrable (finiteSiteSpectrum z V N) := by
  have zi : Integrable (logSiteMode z) := (li z).congr (by
    filter_upwards [show ∀ᵐ t : ℝ, t≠0 by simp [ae_iff]] with t ht; exact (log_site_regular z ht).symm)
  exact (zi.add (integrable_finset_sum _ (fun j _ => (mi j z).const_mul _))).div_const _

theorem site_spectrum_even (z V : ℝ) (N : ℕ) (t : ℝ) : finiteSiteSpectrum z V N (-t)=finiteSiteSpectrum z V N t := by
  simp only [finite_site_modes,logSiteMode,density_even,neg_mul,neg_div,Real.sinc_neg,Real.cos_neg]

def siteSpatialCopy (z V : ℝ) (N : ℕ) (u : ℝ) :=
  (logCoshCost (u+z)+logCoshCost (u-z))/2-logCoshCost u+
    ∑ j ∈ Finset.range N,V^(j+1)*((siteProfile j (u+z)+siteProfile j (u-z))/2)

theorem site_cosine_transform (z V u : ℝ) (N : ℕ) :
    (∫ t : ℝ, Real.cos (t*u)*finiteSiteSpectrum z V N t)=siteSpatialCopy z V N u := by
  have weighted (f : ℝ → ℝ) (i : Integrable f) : Integrable (fun t : ℝ => Real.cos (t*u)*f t) := by
    apply i.norm.mono' ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable.mul i.aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      change ‖Real.cos (t*u)*f t‖ ≤ ‖f t‖
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have zi : Integrable (logSiteMode z) := (li z).congr (by
    filter_upwards [show ∀ᵐ t : ℝ, t≠0 by simp [ae_iff]] with t ht; exact (log_site_regular z ht).symm)
  let A (j : ℕ) (t : ℝ) := V^(j+1)*(Real.cos (t*u)*M j z t)
  have ai (j : ℕ) : Integrable (A j) := (weighted _ (mi j z)).const_mul _
  have e (t : ℝ) : Real.cos (t*u)*finiteSiteSpectrum z V N t=
      (Real.cos (t*u)*logSiteMode z t+∑ j ∈ Finset.range N,A j t)/4 := by
    unfold finiteSiteSpectrum
    rw [←mul_div_assoc,mul_add,Finset.mul_sum]; congr 2
    apply Finset.sum_congr rfl; intro j _; dsimp [A]; ring
  simp_rw [e,integral_div,integral_add (weighted _ zi) (integrable_finset_sum _ (fun j _ => ai j)),
    integral_finset_sum _ (fun j _ => ai j),A,integral_const_mul,site_positive_copy,site_zero_copy]
  rw [siteSpatialCopy]
  simp_rw [show ∀ a b : ℝ, a*(4*b)=4*(a*b) by intros; ring,←Finset.mul_sum]; ring

end SurveyPropagation.Fourier
