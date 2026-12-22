module
public import SPAnalysis.CommonGram
import all SPAnalysis.CommonGram
public import SPAnalysis.GramIntegration
import all SPAnalysis.GramIntegration
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal BigOperators

namespace SurveyPropagation.Common

def gramWeight (k j : ℕ) : ℝ := amplitude k*metricWeight k j

theorem gram_weight_pos {k : ℕ} (hk : 6 ≤ k) (j : ℕ) : 0 < gramWeight k j := by
  have km : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<k by omega))
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  exact mul_pos (show 0<amplitude k by unfold amplitude; positivity) (metric_weight_pos k j)

theorem gram_weight_summable {k : ℕ} (hk : 6 ≤ k) : Summable (gramWeight k) := (weight_summable (by omega : 3 ≤ k)).mul_left _

private theorem terms {k : ℕ} (hk : 6 ≤ k) (x y : Law) :
    Summable (fun j => gramWeight k j*(moment x (j+1)-moment y (j+1))^2) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (gram_weight_pos hk _).le (sq_nonneg _)) _ (gram_weight_summable hk)
  intro j
  apply mul_le_of_le_one_right (gram_weight_pos hk j).le
  have upper (x : Law) : moment x (j+1) ≤ 1 := by simpa [moment] using moment_antitone x (Nat.zero_le (j+1))
  apply (sq_le_one_iff_abs_le_one _).mpr
  exact abs_le.mpr ⟨by linarith only [upper y,moment_nonneg x (j+1)],by linarith only [upper x,moment_nonneg y (j+1)]⟩

theorem common_factor_nonneg {k : ℕ} (hk : 6 ≤ k) : 0 ≤ factor k := by
  have hw (h : ℕ) (hh : 1≤h) : 0 ≤ weight k h := pow_nonneg (b_nonneg hh k) _
  have hz : 0 ≤ z k := by unfold z p; positivity
  exact mul_nonneg (amplitude_nonneg (by omega))
    (add_nonneg (hw 4 (by decide)) ((mul_nonneg (add_nonneg (div_nonneg hz (by norm_num : (0:ℝ)≤2))
      (sq_nonneg _)) (hw 1 (by decide))).trans (le_max_left _ _)))

theorem contraction_at_factor {k : ℕ} (hk : 6 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x y : Law} (hx : inClass k x) (hy : inClass k y) :
    squaredDistance (gramWeight k) (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y) ≤
      (factor k)^2*squaredDistance (gramWeight k) x y := by
  let ρ := countRate k t.toNNReal
  let u := productLaw (k-1) (by omega) y
  let v := productLaw (k-1) (by omega) x
  let a (i : ℕ) := amplitude k*metricScale k i
  let inp (i : ℕ) := moment x (i+1)-moment y (i+1)
  let D := squaredDistance (gramWeight k) x y
  have a0 (i : ℕ) : 0 < a i := mul_pos (density_rate k hk ht).1 (scale_pos ..)
  have wt (i : ℕ) : a i/((i:ℝ)+1)=gramWeight k i := by dsimp only [a,gramWeight,metricWeight]; ring
  have fr (t' : Icc (0:ℝ) 1) (s : Finset ℕ) (g : Fourier.ModeSpace) :
      (∑ j ∈ s, a j*(inner ℝ (Fourier.attenuationMap ρ (mixedWarnings u v t') (Fourier.unitCoord j)) g)^2) ≤ factor k*‖g‖^2 :=
    common_gram_sections hk (common_mixed_damping hk ht hx hy t') s g
  have gap (i : ℕ) : |Fourier.shock ρ u v i| ≤ a i*|inp i| := by
    simp only [Fourier.shock,u,v,productLaw_moment,abs_mul,abs_of_nonneg (NNReal.coe_nonneg ρ)]
    have pp := abs_pow_sub_pow_le (a := moment x (i+1)) (b := moment y (i+1)) (n := k-1)
    rw [abs_of_nonneg (moment_nonneg _ _),abs_of_nonneg (moment_nonneg _ _),show k-1-1=k-2 by omega] at pp
    have hi := pow_le_pow_left₀ ((moment_nonneg x _).trans (le_max_left _ _)) (max_le (class_cap hx i) (class_cap hy i)) (k-2)
    have hcap := mul_le_mul (density_rate k hk ht).2 hi (pow_nonneg ((moment_nonneg x _).trans (le_max_left _ _)) _) (density_rate k hk ht).1.le
    have hh := mul_le_mul_of_nonneg_right hcap (abs_nonneg (inp i))
    apply (mul_le_mul_of_nonneg_left pp (NNReal.coe_nonneg ρ)).trans
    dsimp only [inp,a,metricScale,ρ] at hh ⊢
    linarith only [hh]
  have d0 : 0 ≤ D := tsum_nonneg fun i => mul_nonneg (gram_weight_pos hk i).le (sq_nonneg _)
  have inputSum (N : ℕ) : (∑ i ∈ Finset.range N, a i/((i:ℝ)+1)*(inp i)^2) ≤ D := by
    simp_rw [wt]
    exact (terms hk x y).sum_le_tsum _ (fun i _ => mul_nonneg (gram_weight_pos hk _).le (sq_nonneg _))
  have hu := finiteInverse_productLaw (k-1) (by omega) y hy.2.2.1
  have hv := finiteInverse_productLaw (k-1) (by omega) x hx.2.2.1
  apply Real.tsum_le_of_sum_range_le (fun i => mul_nonneg (gram_weight_pos hk _).le (sq_nonneg _))
  intro N
  have en := Fourier.integrated_gram_bound ρ u v hu hv a inp a0 (common_factor_nonneg hk) d0 fr gap inputSum (Finset.range N)
  simp_rw [wt] at en
  simpa only [Response.output_as_mean] using en

theorem six_contraction {k : ℕ} (hk : 6 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x y : Law} (hx : inClass k x) (hy : inClass k y) :
    squaredDistance (gramWeight k) (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y) ≤
      (797/1000:ℝ)^2*squaredDistance (gramWeight k) x y :=
  (contraction_at_factor hk ht hx hy).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (common_factor_nonneg hk) (factor_bound hk).le _)
    (tsum_nonneg fun i => mul_nonneg (gram_weight_pos hk i).le (sq_nonneg _)))

end SurveyPropagation.Common
