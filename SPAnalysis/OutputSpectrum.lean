module
public import SPAnalysis.OneInsertion
import all SPAnalysis.OneInsertion
public import SPAnalysis.ResponseVector
import all SPAnalysis.ResponseVector
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

theorem seed_response (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (p : Message) :
    ⟪seed p,responseVector ρ w hw⟫=2*meanSiteChange ρ w p := by
  let F (ω : Frequencies) := basicFeature p ω*responseFeature ρ w ω
  have eqn (ω : Frequencies) : F ω=singleGround p ω.1 ω.2*(damping ρ w ω.1 ω.2-1) := by
    unfold F basicFeature responseFeature singleGround
    linear_combination (feature ω.1 ω.2 p*(damping ρ w ω.1 ω.2-1))*(Real.sq_sqrt (density_nonneg ω.1 ω.2))
  have fi : Integrable F frequencyMeasure := by
    have i := L2.integrable_inner (𝕜 := ℝ) (seed p) (responseVector ρ w hw)
    apply i.congr
    filter_upwards [seed_rep p,response_rep ρ w hw] with ω h g
    rw [h,g]; simp [F,RCLike.inner_apply,mul_comm]
  have val : (∫ ω, F ω ∂frequencyMeasure)=2*meanSiteChange ρ w p := by
    rw [frequencyMeasure,integral_prod F fi]
    have i := fi.integral_prod_left
    change Integrable (fun n : ℕ => ∫ t : ℝ, F (n,t)) (Measure.count : Measure ℕ) at i
    rw [integral_countable' i]
    simpa only [eqn,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using (insertion_spectrum ρ w p).tsum_eq
  rw [MeasureTheory.L2.inner_def,←val]
  apply integral_congr_ae
  filter_upwards [seed_rep p,response_rep ρ w hw] with ω h g
  rw [h,g]; simp [F,RCLike.inner_apply,mul_comm]

private theorem root_cap (r : ℕ) (z : Pair) : Response.rootTest r z ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (root z.1 z.2).2.1 _,pow_le_one₀ (root z.1 z.2).2.1 (root z.1 z.2).2.2.le⟩

private theorem root_int (μ : Measure Pair) [IsFiniteMeasure μ] (r : ℕ) : Integrable (Response.rootTest r) μ :=
  (integrable_const (μ := μ) (1:ℝ)).mono' (((measurable_subtype_coe.comp measurable_root).pow_const r).aestronglyMeasurable)
    (ae_of_all _ fun z => by change ‖Response.rootTest r z‖ ≤ 1; rw [Real.norm_of_nonneg (root_cap r z).1]; exact (root_cap r z).2)

private theorem root_mean_mem (ρ : ℝ≥0) (w : Law) (r : ℕ) : Response.mean (Response.pairLaw ρ w) (Response.rootTest r) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun z => (root_cap r z).1),?_⟩
  simpa [Response.mean] using integral_mono (root_int (Response.pairLaw ρ w : Measure Pair) r)
    (integrable_const (μ := (Response.pairLaw ρ w : Measure Pair)) (1:ℝ)) (fun z => (root_cap r z).2)

private theorem response_series (ρ : ℝ≥0) (w : Law) (p : Message) :
    HasSum (fun j : ℕ => (4*Response.mean (Response.pairLaw ρ w) (Response.rootTest (j+1))/((j:ℝ)+1))*(p:ℝ)^(j+1))
      (2*meanSiteChange ρ w p) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let ν := (signLaw ρ w : Measure Factor)
  let F (j : ℕ) (z : Pair) := (p:ℝ)^(j+1)/((j:ℝ)+1)*(Response.rootTest (j+1) z+Response.rootTest (j+1) z.swap)
  have ri (j : ℕ) := root_int μ (j+1)
  have si (j : ℕ) : Integrable (fun z : Pair => Response.rootTest (j+1) z.swap) μ :=
    (show Integrable (Response.rootTest (j+1)) (ν.prod ν) from ri j).swap
  have fi (j : ℕ) : Integrable (F j) μ := ((ri j).add (si j)).const_mul _
  have cap (j : ℕ) (z : Pair) : ‖F j z‖ ≤ 2*(p:ℝ)^(j+1) := by
    have u := root_cap (j+1) z
    have v := root_cap (j+1) z.swap
    have pp := pow_nonneg p.2.1 (j+1)
    dsimp only [F]; rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg pp (by positivity)) (add_nonneg u.1 v.1))]
    exact (mul_le_mul (div_le_self pp (le_add_of_nonneg_left (Nat.cast_nonneg _))) (add_le_add u.2 v.2) (add_nonneg u.1 v.1) pp).trans_eq (by ring)
  have sg := (summable_nat_add_iff 1).mpr (hasSum_geometric_of_lt_one p.2.1 p.2.2).summable
  have sn : Summable (fun j => ∫ z, ‖F j z‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (sg.mul_left 2)
    intro j
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono (fi j).norm (integrable_const (μ := μ) _) (cap j)
  have hs := (hasSum_integral_of_summable_integral_norm fi sn).mul_left 2
  have val (z : Pair) : (∑' j, F j z)=siteChange p z := (single_series p z).tsum_eq
  simp_rw [val] at hs
  apply hs.congr_fun; intro j
  change _=2*∫ z, (p:ℝ)^(j+1)/((j:ℝ)+1)*(Response.rootTest (j+1) z+Response.rootTest (j+1) z.swap) ∂μ
  rw [integral_const_mul,integral_add (ri j) (si j)]
  have symm : (∫ z, Response.rootTest (j+1) z.swap ∂μ)=(∫ z, Response.rootTest (j+1) z ∂μ) :=
    integral_prod_swap (μ := ν) (ν := ν) (Response.rootTest (j+1))
  rw [symm]; dsimp only [Response.mean,μ]; ring

/-- The moment of the true field response is its Fourier coordinate. The
subtraction of the undamped field makes the representing vector square-integrable. -/
theorem coordinate_response (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (r : ℕ) :
    ⟪coordVector r,responseVector ρ w hw⟫ =
      4*Response.mean (Response.pairLaw ρ w) (Response.rootTest (r+1))/((r:ℝ)+1) := by
  let F (p : Message) := 2*meanSiteChange ρ w p
  let B (j : ℕ) := 4*Response.mean (Response.pairLaw ρ w) (Response.rootTest (j+1))/((j:ℝ)+1)
  have cap (j : ℕ) : |B j| ≤ 4 := by
    have h := root_mean_mem ρ w (j+1)
    dsimp only [B]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) h.1) (by positivity))]
    exact (div_le_self (mul_nonneg (by norm_num) h.1) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (mul_le_of_le_one_right (by norm_num) h.2)
  have eqn (n : ℕ) : ⟪probeVector r n,responseVector ρ w hw⟫=probeValue r (radius n) F := by
    simp only [probeVector,featureVector,sum_inner,real_inner_smul_left,seed_response,probeValue,F]
  exact tendsto_nhds_unique ((probe_vector_limit r).inner tendsto_const_nhds)
    ((sample_limit r cap (response_series ρ w)).congr fun n => (eqn n).symm)

end SurveyPropagation.Fourier
