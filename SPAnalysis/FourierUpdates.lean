module
public import SPAnalysis.OutputSpectrum
import all SPAnalysis.OutputSpectrum
public import SPAnalysis.FrequencyBaseline
import all SPAnalysis.FrequencyBaseline
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Complex
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace SurveyPropagation.Fourier

theorem half_integral {f : ℝ → ℝ} (hi : Integrable f) (he : ∀ t, f (-t)=f t) :
    (∫ t : ℝ, f t)=2*∫ t in Ioi (0:ℝ), f t := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hi.integrableOn hi.integrableOn
  have e := integral_comp_neg_Ioi 0 f
  simp only [neg_zero,he] at e
  linarith only [h,e]

theorem damping_even (ρ : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) : damping ρ w n (-t)=damping ρ w n t := by
  rw [←pair_character,←pair_character]
  congr 1; funext z
  simp only [character,pair_mode_real,neg_mul,Real.cos_neg]

theorem expected_site_halfline (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    HasSum (fun n => (1/2:ℝ)*∫ t in Ioi (0:ℝ), siteSpectrum ρ w n t)
      ((∫ z, siteCost z.1 z.2 ∂(Response.pairLaw ρ w : Measure Pair))-
        ((ρ:ℝ)*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2)) := by
  apply (expected_site_series ρ w hw).congr_fun
  intro n
  rw [half_integral (site_spectrum_integrable ρ w hw n) (fun t => by simp [siteSpectrum,density_even,damping_even])]
  ring

def momentSpectrum (ρ : ℝ≥0) (w : Law) (r : ℕ) (ω : Frequencies) :=
  signedCoefficient r ω*damping ρ w ω.1 ω.2

private theorem moment_spectrum_int (ρ : ℝ≥0) (w : Law) (r : ℕ) : Integrable (momentSpectrum ρ w r) frequencyMeasure := by
  have fi := signed_coefficient_int r
  have dm : Measurable (fun ω : Frequencies => damping ρ w ω.1 ω.2) :=
    measurable_from_prod_countable_right (damping_measurable ρ w)
  apply fi.norm.mono' (fi.aestronglyMeasurable.mul dm.aestronglyMeasurable)
  apply ae_of_all; intro ω
  change ‖signedCoefficient r ω*damping ρ w ω.1 ω.2‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ damping ρ w ω.1 ω.2 from Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (damping_le_one ..)

theorem signed_even (r n : ℕ) (t : ℝ) : signedCoefficient r (n,-t)=signedCoefficient r (n,t) := by
  have eqn (h : ℕ) : coefficient (node n (-t)) h=conj (coefficient (node n t) h) := by
    have en : node n (-t)=conj (node n t) := by apply Complex.ext <;> simp [node]
    induction h with
    | zero => simp [coefficient]
    | succ j ih => rw [en] at ih; simp only [coefficient,en,ih,map_div₀,map_mul,map_sub,map_natCast,map_add,map_one]
  simp [signedCoefficient,eqn,density_even]

theorem moment_spectrum_value (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (r : ℕ) :
    (∫ ω, momentSpectrum ρ w r ω ∂frequencyMeasure)=
    (4*Response.mean (Response.pairLaw ρ w) (Response.rootTest (r+1))-2)/((r:ℝ)+1) := by
  have eqn : ⟪coordVector r,responseVector ρ w hw⟫ =
      ∫ ω, momentSpectrum ρ w r ω-signedCoefficient r ω ∂frequencyMeasure := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coordVector_rep r,response_rep ρ w hw] with ω h v
    rw [h,v]
    simp only [RCLike.inner_apply,conj_trivial,responseFeature,momentSpectrum,signedCoefficient]
    linear_combination ((coefficient (node ω.1 ω.2) (r+1)).re*(damping ρ w ω.1 ω.2-1))*(Real.sq_sqrt (density_nonneg ω.1 ω.2))
  rw [integral_sub (moment_spectrum_int ρ w r) (signed_coefficient_int r),coefficient_mass,coordinate_response] at eqn
  rw [neg_div] at eqn
  rw [sub_div]
  linarith only [eqn]

/-- The moment formula, with the paper's one-half and positive-frequency
normalization, for the actual Poisson survey-propagation iteration. -/
theorem updated_moment_halfline (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (hx : finiteInverse x) (r : ℕ) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    HasSum (fun n => (((r:ℝ)+1)/2)*(∫ t in Ioi (0:ℝ), momentSpectrum ρ w r (n,t)))
      (moment (update k hk α x) (r+1)-1/2) := by
  let ρ := countRate k α
  let w := productLaw (k-1) (by omega) x
  let F := momentSpectrum ρ w r
  have hi : Integrable F frequencyMeasure := moment_spectrum_int ρ w r
  have sections : ∀ n : ℕ, Integrable (fun t : ℝ => F (n,t)) :=
    Measure.ae_count_iff.mp ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1
  have ins := hi.integral_prod_left
  change Integrable (fun n : ℕ => ∫ t : ℝ, F (n,t)) (Measure.count : Measure ℕ) at ins
  have su : Summable (fun n : ℕ => ∫ t : ℝ, F (n,t)) := (integrable_count_iff.mp ins).of_norm
  have totals : (∑' n : ℕ, ∫ t : ℝ, F (n,t)) = ∫ ω, F ω ∂frequencyMeasure := by
    rw [frequencyMeasure,integral_prod F hi,integral_countable' ins]
    simp [measureReal_def]
  have h := su.hasSum.mul_left (((r:ℝ)+1)/4)
  rw [totals] at h
  have val := moment_spectrum_value ρ w (finiteInverse_productLaw _ _ _ hx) r
  change (∫ ω, F ω ∂frequencyMeasure)=_ at val
  rw [val] at h
  rw [Response.output_as_mean]
  convert h.congr_fun (g := fun n => (((r:ℝ)+1)/2)*(∫ t in Ioi (0:ℝ), F (n,t))) (fun n => ?_) using 1
  · change _=(((r:ℝ)+1)/4)*((4*Response.mean (Response.pairLaw ρ w) (Response.rootTest (r+1))-2)/((r:ℝ)+1))
    field_simp; ring
  · rw [half_integral (sections n) (fun t => by simp [F,momentSpectrum,signed_even,damping_even])]
    ring

end SurveyPropagation.Fourier
