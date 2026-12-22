module
public import Unified.SpectralCounts
import all Unified.SpectralCounts
@[expose] public section


/-! Integrability of the unbounded site functional and signed insertion
for the physical Poisson law, followed by their fixed-count expansions. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

def invSurv (p : Square) := (1-(p.1:ℝ))⁻¹
def invPrior (p : Square) := (p.1:ℝ)⁻¹

theorem invSurv_m : Measurable invSurv := by unfold invSurv; fun_prop
theorem invPrior_m : Measurable invPrior := by unfold invPrior; fun_prop

theorem inverse_product {S : Law} (hs : Integrable invPrior (S : Measure Square)) (n : ℕ) :
    Integrable invPrior (starClause n S S : Measure Square) ∧
    (∫ p, invPrior p ∂(starClause n S S : Measure Square)) =
      (∫ p, invPrior p ∂(S : Measure Square))^(n+1) := by
  induction n with
  | zero => simpa [starClause] using hs
  | succ n ih =>
    rw [starClause,mulLaw_measure,integrable_map_measure invPrior_m.aestronglyMeasurable
      measurable_pairProduct.aemeasurable,integral_map measurable_pairProduct.aemeasurable
        invPrior_m.aestronglyMeasurable]
    have e (z : Square × Square) : invPrior (pairProduct z) = invPrior z.1 * invPrior z.2 :=
      mul_inv _ _
    constructor
    · exact (ih.1.mul_prod hs).congr (Eventually.of_forall fun z => (e z).symm)
    · simp_rw [e]
      rw [integral_prod_mul,ih.2,pow_succ _ (n+1)]

theorem inverse_row {Q : Law} (h : PriorSurvival Q) (d n : ℕ) :
    Integrable invSurv (fixedRow d Q n : Measure Square) ∧
    (∫ p, invSurv p ∂(fixedRow d Q n : Measure Square)) =
      (∫ p, invSurv p ∂(warning d Q : Measure Square))^n := by
  cases n with
  | zero => simp [fixedRow,invSurv]; exact integrable_dirac (by simp)
  | succ n =>
    let S := warning d Q
    have hs : Integrable invPrior (flipLaw S : Measure Square) ∧
        (∫ p, invPrior p ∂(flipLaw S : Measure Square)) =
          ∫ p, invSurv p ∂(S : Measure Square) := by
      rw [flipLaw,ProbabilityMeasure.toMeasure_map,
        integrable_map_measure invPrior_m.aestronglyMeasurable flipPair_meas.aemeasurable,
        integral_map flipPair_meas.aemeasurable invPrior_m.aestronglyMeasurable]
      exact ⟨(h.starClause Q (d-1)).2,rfl⟩
    have he := inverse_product hs.1 n
    rw [hs.2] at he
    rw [fixedRow]
    rw [flipLaw,ProbabilityMeasure.toMeasure_map,
      integrable_map_measure invSurv_m.aestronglyMeasurable flipPair_meas.aemeasurable,
      integral_map flipPair_meas.aemeasurable invSurv_m.aestronglyMeasurable]
    have e (x : Square) : invSurv (flipPair x) = invPrior x := by
      unfold invSurv invPrior flipPair flipUnit; simp
    simp only [Function.comp_def,e]
    exact he

theorem poisson_inverse {Q : Law} (h : PriorSurvival Q) {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    PriorSurvival (poissonRow d r Q) := by
  refine ⟨poisson_safe h d r,invSurv_m.aestronglyMeasurable,?_⟩
  change HasFiniteIntegral invSurv (poissonRow d r Q : Measure Square)
  rw [row_series,hasFiniteIntegral_def,lintegral_sum_measure]
  let M := ∫ p, invSurv p ∂(warning d Q : Measure Square)
  have he (n : ℕ) : (∫⁻ p, ‖invSurv p‖ₑ ∂part d r Q n) =
      ENNReal.ofReal (pmf (r * (d+1:ℝ)/2) n * M^n) := by
    have hi : Integrable invSurv (part d r Q n) :=
      (inverse_row h d n).1.smul_measure_nnreal
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
    have hh (p : Square) : ‖invSurv p‖ = invSurv p :=
      Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr p.1.property.2))
    simp_rw [hh]
    rw [part,integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mass_eq hr,
      (inverse_row h d n).2]
  simp_rw [he]
  have hM : 0 ≤ M := integral_nonneg fun p =>
    inv_nonneg.mpr (sub_nonneg.mpr p.1.property.2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold pmf; positivity)
    (pmf_moment _ M).summable]
  exact ENNReal.ofReal_lt_top

def site (z : Pair) : ℝ := bracket (Z (pri z)) (Z (post z))

theorem site_mean {Q : Law} (h : PriorSurvival Q) (hc : Calibrated (Q : Measure Square))
    {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    HasSum (fun n => pmf (r * (d+1:ℝ)) n * conditioned d Q site n)
      (poissonSite d r Q) := by
  let R := poissonRow d r Q
  let f (p : Square) := bracket (1-(p.1:ℝ)) (1-(p.2:ℝ))
  have hm : Measurable f := by unfold f bracket; fun_prop
  have hs := (poisson_inverse h hr d).starClause R 1
  have hc' : Calibrated (R : Measure Square) := iidRow_calibrated hc (signCounts d r) d
  have hi : Integrable f (starClause 1 R R : Measure Square) :=
    clause_bracket_integrable (starClause_calibrated hc' hc' 1) hs.1 hs.2
  change Integrable f (mulLaw R R : Measure Square) at hi
  rw [mulLaw_measure,integrable_map_measure hm.aestronglyMeasurable
    measurable_pairProduct.aemeasurable] at hi
  change HasSum _ (∫ p, f p ∂(mulLaw R R : Measure Square))
  rw [mulLaw_measure,integral_map measurable_pairProduct.aemeasurable hm.aestronglyMeasurable]
  exact total_count hr (d := d) (Q := Q) (f := site) hi

def added (d : ℕ) (Q R : Law) (z : Pair) := raw d R z - raw d Q z

theorem signed_mean {ρ : ProbabilityMeasure UnitI} {A Q R : Law} {d : ℕ} {r : ℝ}
    (hd : 1 ≤ d) (hr : 0 ≤ r) (F : PriorFixed ρ d r)
    (hA : A ∈ admissible ρ) (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    HasSum (fun n => pmf (r * (d+1:ℝ)) n * conditioned d A (added d Q R) n)
      (signedCost d r A Q R) := by
  have ha := priorSurvival_of_admissible hA F.below F.integrable
  have ht := F.preserves hA
  have hp := priorSurvival_of_admissible ht F.below F.integrable
  let g (x : Square) := localMean d R x - localMean d Q x
  have ig : Integrable g (treeUpdate d r A : Measure Square) :=
    (mean_clause hd ht hR hp).1.sub (mean_clause hd ht hQ hp).1
  have mg := ig.aestronglyMeasurable
  rw [tree_law hA.2 ha, physical] at mg ig
  rw [integrable_map_measure mg out_m.aemeasurable,integrable_withDensity_iff_integrable_smul'
    t_m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at ig
  have hs := poisson_safe ha d r
  have hu : ∀ᵐ z ∂both (poissonRow d r A), ((out z).1:ℝ) < 1 := by
    unfold both
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with z hz
    have ne : N (pri z) < Z (pri z) := by
      change (1-(z.1.1:ℝ)) * z.2.1 < 1 - (z.1.1:ℝ) * z.2.1
      change (z.2.1:ℝ) < 1 at hz
      linarith
    exact (div_lt_one (lt_of_le_of_lt (N_pos _) ne)).mpr ne
  have eq := hQ.1.trans hR.1.symm
  apply total_count hr (d := d) (Q := A) (f := added d Q R)
  refine ig.congr ?_
  filter_upwards [denom hs,hu] with z hz hu'
  rw [smul_eq_mul,t,ENNReal.toReal_ofReal (div_nonneg (Z_pos _) hz.le)]
  exact (signed_insertion (Z (post z)) (out z).2 hz ⟨(out z).1.property.1,hu'⟩
    (starClause_calibrated hQ.2 hQ.2 (d-1)) (starClause_calibrated hR.2 hR.2 (d-1))
    (starClause_prior_eq eq eq (d-1))).symm

end Stationarity.PoissonMix
