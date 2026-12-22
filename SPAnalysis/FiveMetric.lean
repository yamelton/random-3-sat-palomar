module
public import SPAnalysis.FiveFrame
import all SPAnalysis.FiveFrame
public import SPAnalysis.GramIntegration
import all SPAnalysis.GramIntegration
@[expose] public section


noncomputable section
open MeasureTheory Set Filter SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global

def fiveMetric (ρ : ℝ≥0) (i : ℕ) := (ρ:ℝ)*fiveWeight i/((i:ℝ)+1)

theorem five_metric_pos {ρ : ℝ≥0} (rp : 0<ρ) (i : ℕ) : 0<fiveMetric ρ i :=
  div_pos (mul_pos (show 0<(ρ:ℝ) from rp) (mul_pos (by norm_num) (pow_pos (five_upper_pos i) _))) (by positivity)

theorem five_metric_summable (ρ : ℝ≥0) : Summable (fiveMetric ρ) := by
  have s : Summable (fun i : ℕ => 1/(((i+1:ℕ):ℝ)^4)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<4))
  apply (s.mul_left ((ρ:ℝ)*4*(7/8:ℝ)^3)).congr_atTop
  apply eventually_atTop.mpr; refine ⟨headSize,?_⟩
  intro i hi
  simp only [fiveMetric,fiveWeight,fiveUpper,inputUpper,if_neg (Nat.not_lt.mpr hi),Nat.cast_add_one]
  field_simp <;> ring

theorem five_contraction (data : FiveTests) {t : ℝ} (ht : t∈domain 5) {x y : SurveyPropagation.Law}
    (hx : Common.inClass 5 x) (hy : Common.inClass 5 y) :
    let ρ := countRate 5 t.toNNReal
    squaredDistance (fiveMetric ρ) (update 5 (by decide) t.toNNReal x) (update 5 (by decide) t.toNNReal y) ≤
      (99/100:ℝ)^2*squaredDistance (fiveMetric ρ) x y := by
  let ρ := countRate 5 t.toNNReal
  let u := productLaw 4 (by decide) y
  let v := productLaw 4 (by decide) x
  let a := fun i => (ρ:ℝ)*fiveWeight i
  let inp := fun i : ℕ => SurveyPropagation.moment x (i+1)-SurveyPropagation.moment y (i+1)
  let D := squaredDistance (fiveMetric ρ) x y
  have rp : 0<ρ := by
    have h := Real.toNNReal_pos.mpr (density_pos 5 (by decide) t ht)
    dsimp only [ρ,countRate]; positivity
  have mp := five_metric_pos rp
  have a0 (i : ℕ) : 0<a i := mul_pos (show 0<(ρ:ℝ) from rp) (mul_pos (by norm_num) (pow_pos (five_upper_pos i) _))
  have t0 (i : ℕ) : 0≤fiveMetric ρ i*(inp i)^2 := mul_nonneg (mp i).le (sq_nonneg _)
  have sm : Summable (fun i => fiveMetric ρ i*(inp i)^2) := by
    apply Summable.of_nonneg_of_le t0 _ (five_metric_summable ρ)
    intro i; apply mul_le_of_le_one_right (mp i).le
    have upper (z : SurveyPropagation.Law) : SurveyPropagation.moment z (i+1)≤1 := by
      simpa [SurveyPropagation.moment] using moment_antitone z (Nat.zero_le (i+1))
    apply (sq_le_one_iff_abs_le_one _).mpr
    dsimp [inp]; exact abs_le.mpr ⟨by linarith only [upper y,moment_nonneg x (i+1)],by linarith only [upper x,moment_nonneg y (i+1)]⟩
  have d0 : 0≤D := tsum_nonneg t0
  have gap (i : ℕ) : |shock ρ u v i| ≤ a i*|inp i| := by
    have p := abs_pow_sub_pow_le (a:=SurveyPropagation.moment x (i+1)) (b:=SurveyPropagation.moment y (i+1)) (n:=4)
    rw [abs_of_nonneg (moment_nonneg x _),abs_of_nonneg (moment_nonneg y _)] at p
    have cap := pow_le_pow_left₀ ((moment_nonneg x _).trans (le_max_left _ _)) (max_le (five_upper_caps hx i) (five_upper_caps hy i)) 3
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num : 0≤(4:ℝ))) (abs_nonneg (inp i))
    simp only [shock,u,v,productLaw_moment,abs_mul,abs_of_nonneg ρ.coe_nonneg]
    have p' : |(SurveyPropagation.moment x (i+1))^4-(SurveyPropagation.moment y (i+1))^4| ≤
        4*max (SurveyPropagation.moment x (i+1)) (SurveyPropagation.moment y (i+1))^3*|inp i| := by
      convert! p using 1; dsimp only [inp]; norm_num; ring
    have z := mul_le_mul_of_nonneg_left (p'.trans h) ρ.coe_nonneg
    simpa only [a,fiveWeight,mul_assoc,inp] using z
  apply Real.tsum_le_of_sum_range_le (fun i => mul_nonneg (mp i).le (sq_nonneg _))
  intro N
  have bound := integrated_gram_bound ρ u v (finiteInverse_productLaw _ _ y hy.2.2.1)
    (finiteInverse_productLaw _ _ x hx.2.2.1) a inp a0 (by norm_num : (0:ℝ)≤99/100) d0
    (fun z => five_rate_frame data ht y x hy hx z) gap
    (fun n => sm.sum_le_tsum (Finset.range n) (fun i _ => t0 i)) (Finset.range N)
  simpa only [Response.output_as_mean] using! bound

end SPA.Global
