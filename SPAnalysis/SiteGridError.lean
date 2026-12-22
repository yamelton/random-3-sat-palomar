module
public import SPAnalysis.ExpectedSiteMesh
import all SPAnalysis.ExpectedSiteMesh
@[expose] public section


noncomputable section
open MeasureTheory Filter
open scoped BigOperators NNReal Topology
namespace SurveyPropagation.Fourier

def siteCenter (N : ℕ) (a : Pair) := siteSpatialCopy (fieldDifference a) (fieldAmplitude a.1 a.2) N 0

theorem physical_site_center (N : ℕ) (a : Pair) :
    siteCenter N a=siteMode 0 a+∑ j ∈ Finset.range N,siteMode (j+1) a := by
  let z := fieldDifference a
  let V := fieldAmplitude a.1 a.2
  have pe (j : ℕ) : siteProfile j (-z)=siteProfile j z := by simp [siteProfile,neg_div]
  have le : logCoshCost (-z)=logCoshCost z := by simp [logCoshCost,neg_div]
  change siteSpatialCopy z V N 0=_
  simp only [siteSpatialCopy,zero_add,zero_sub,pe,le,show logCoshCost 0=0 by simp [logCoshCost],sub_zero,
    show ∀ y : ℝ,(y+y)/2=y by intros; ring]
  congr 1; apply Finset.sum_congr rfl; intro j _
  simp only [siteMode,ratio_eq,mul_pow,siteProfile,V,z]; ring

private theorem ci (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (N : ℕ) :
    Integrable (siteCenter N) (Response.pairLaw ρ w : Measure Pair) := by
  rw [funext (physical_site_center N)]
  exact (site_int ρ w hw 0).add (integrable_finset_sum _ fun j _ => site_int ρ w hw (j+1))

theorem expected_site_mesh_copy_error (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (N : ℕ) {D : ℝ} (d : 0<D) :
    let μ := (Response.pairLaw ρ w : Measure Pair)
    |(∑' j : ℤ, dampedSiteCell ρ w N ((j:ℝ)/D))/D-∫ a, siteCenter N a ∂μ| ≤
    10*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/(Real.exp (Real.pi*D)-1) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let F (j : ℤ) := fieldSiteCell N ((j:ℝ)/D)
  let A (a : Pair) := (∑' j : ℤ,F j a)/D-siteCenter N a
  let den := Real.exp (Real.pi*D)-1
  have dp : 0<den := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos d))
  have b (a : Pair) : |A a|≤10/den*Real.cosh (fieldDifference a) := by
    have v1 : fieldAmplitude a.1 a.2≤1 := by
      simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ a.1.2.2 a.2.2.1.le a.2.2.2)
    refine (site_mesh_copy_error (Real.sqrt_nonneg _) v1 d (fieldDifference a) N).trans_eq ?_
    dsimp only [den]; ring
  have sums (a : Pair) : Summable (fun j : ℤ => F j a) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (show (1:ℝ)<2 by norm_num))
      ((site_sample_decay (fieldDifference a) (fieldAmplitude a.1 a.2) N d).comp_tendsto Int.tendsto_coe_cofinite)
  have sm : AEStronglyMeasurable (fun a => ∑' j : ℤ,F j a) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (f:=fun s : Finset ℤ => fun a => ∑ j ∈ s,F j a) atTop
    · intro s; exact s.aestronglyMeasurable_fun_sum fun j _ => (expected_site_cell ρ w hw N _).1.1
    · exact ae_of_all μ fun a => (sums a).hasSum
  have fc := field_cosh_mean ρ w hw
  have bound := fc.1.const_mul (10/den)
  have smd : AEStronglyMeasurable (fun a => (∑' j : ℤ,F j a)/D) μ := by
    simpa only [div_eq_mul_inv] using! sm.mul (g:=fun _ => D⁻¹) aestronglyMeasurable_const
  have ai : Integrable A μ := bound.mono' (smd.sub (ci ρ w hw N).1) (ae_of_all μ b)
  have decomp (a : Pair) : (∑' j : ℤ,F j a)/D=A a+siteCenter N a := by dsimp only [A]; ring
  have mean := (site_sample_expectation ρ w hw N d).2.2
  change (∫ a, (∑' j : ℤ,F j a)/D ∂μ)=_ at mean
  simp_rw [decomp,integral_add ai (ci ρ w hw N)] at mean
  dsimp only
  rw [←mean,add_sub_cancel_right]
  have err := norm_integral_le_of_norm_le (f:=A) bound (ae_of_all μ b)
  rw [integral_const_mul,fc.2] at err
  exact err.trans_eq (by dsimp only [den]; ring)

def gridSite (ρ : ℝ≥0) (w : Law) (N : ℕ) (D : ℝ) :=
  (ρ:ℝ)*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2+
    (∑' j : ℤ,dampedSiteCell ρ w N ((j:ℝ)/D))/D

theorem site_grid_error_signed (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (N : ℕ) {D : ℝ} (d : 0<D)
    (hw : finiteInverse (productLaw (k-1) (by omega) x)) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    let μ := (fields k hk α x : Measure Pair)
    let meshErr := 10*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/(Real.exp (Real.pi*D)-1)
    let err := (∫ a, siteCost a.1 a.2 ∂μ)-gridSite ρ w N D
    (-meshErr ≤ err ∧ err ≤ (1/2:ℝ)^N/(N+1:ℕ)*damping ρ w N 0+meshErr) := by
  let ρ := countRate k α
  let w := productLaw (k-1) (by omega) x
  let μ := (fields k hk α x : Measure Pair)
  let val := ∫ a, siteCost a.1 a.2 ∂μ
  let avg := ∫ a, siteCenter N a ∂μ
  let constant := (ρ:ℝ)*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2
  let rest (a : Pair) := -Real.log (1-siteRatio a.1 a.2)-
    ∑ j ∈ Finset.range N,(siteRatio a.1 a.2)^(j+1)/(j+1:ℕ)
  have ac := mean_affine ρ w hw
  have si := true_site_integrable ρ w hw
  have eqn (a : Pair) : rest a=(siteCost a.1 a.2-affineCost a)-siteCenter N a := by
    rw [site_decomposition,physical_site_center]; dsimp only [rest,siteMode]; push_cast; ring
  have total : (∫ a, rest a ∂μ)=val-(constant+avg) := by
    simp_rw [eqn]
    rw [integral_sub (μ:=μ) (f:=fun a => siteCost a.1 a.2-affineCost a) (g:=siteCenter N)
      (si.sub ac.1) (ci ρ w hw N),integral_sub (μ:=μ) (f:=fun a => siteCost a.1 a.2) (g:=affineCost) si ac.1,
      show (∫ a, affineCost a ∂μ)=constant from ac.2]
    dsimp only [val,constant,avg]; ring
  have tr := site_mode_tail k hk α x N
  have copies := expected_site_mesh_copy_error ρ w hw N d
  have cp : |constant+avg-gridSite ρ w N D| ≤
      10*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/(Real.exp (Real.pi*D)-1) := by
    rw [gridSite,show (↑ρ*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2)=constant from rfl,
      add_sub_add_left_eq_sub,abs_sub_comm]
    exact copies
  have m0 : 0 ≤ val-(constant+avg) := by rw [←total]; exact tr.1
  have m1 : val-(constant+avg) ≤ (1/2:ℝ)^N/(N+1:ℕ)*damping ρ w N 0 := by rw [←total]; exact tr.2
  obtain ⟨lo,hi⟩ := abs_le.mp cp
  dsimp only
  constructor <;> change _ ≤ _ <;> linarith only [m0,m1,lo,hi]

theorem site_grid_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (N : ℕ) {D : ℝ} (d : 0<D)
    (hw : finiteInverse (productLaw (k-1) (by omega) x)) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    let μ := (fields k hk α x : Measure Pair)
    |(∫ a, siteCost a.1 a.2 ∂μ)-gridSite ρ w N D| ≤
      (1/2:ℝ)^N/(N+1:ℕ)*damping ρ w N 0+
      10*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/(Real.exp (Real.pi*D)-1) := by
  obtain ⟨lo,hi⟩ := site_grid_error_signed k hk α x N d hw
  refine abs_le.mpr ⟨?_,hi⟩
  apply le_trans _ lo
  apply neg_le_neg
  apply le_add_of_nonneg_left
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

end SurveyPropagation.Fourier
