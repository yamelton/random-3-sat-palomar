module
public import SPAnalysis.SmallFrame
import all SPAnalysis.SmallFrame
public import SPAnalysis.GramIntegration
import all SPAnalysis.GramIntegration
@[expose] public section


noncomputable section
open Set Filter SurveyPropagation SurveyPropagation.Fourier SurveyPropagation.TrialLaw
open scoped NNReal
namespace SPA.Global
set_option maxHeartbeats 800000
attribute [local irreducible] panelBounds

def panelWeight (k i j : ℕ) : ℝ := (panelUpper k i j)^(k-2)/((j:ℝ)+1)

theorem panel_weight_pos {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) (j : ℕ) :
    0<panelWeight k i j := div_pos (pow_pos (panel_upper_positive hk i j) _) (by positivity)

theorem panel_weight_summable {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) :
    Summable (panelWeight k i) := by
  have s : Summable (fun j : ℕ => 1/(((j+1:ℕ):ℝ)^(k-1))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  apply (s.mul_left ((((groupCap k:ℝ)-1)/2)^(k-2))).congr_atTop
  apply eventually_atTop.mpr; refine ⟨headSize,?_⟩
  intro j hj
  simp only [panelWeight,panelUpper,inputUpper,if_neg (Nat.not_lt.mpr hj),Nat.cast_add_one]
  rcases hk with rfl|rfl <;> norm_num [groupCap] <;> field_simp <;> ring

theorem small_panel_contraction {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i)
    {x y : SurveyPropagation.Law} (hx : x∈smallCarrier k i (groupCap k:ℝ)) (hy : y∈smallCarrier k i (groupCap k:ℝ)) :
    squaredDistance (panelWeight k i) (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y) ≤
      (panelFactor k)^2*squaredDistance (panelWeight k i) x y := by
  let ρ := countRate k t.toNNReal
  let u := productLaw (k-1) (by omega) y
  let v := productLaw (k-1) (by omega) x
  let A := panelScale k i
  let a (j : ℕ) := A*(panelUpper k i j)^(k-2)
  let d (j : ℕ) := SurveyPropagation.moment x (j+1)-SurveyPropagation.moment y (j+1)
  have ap : 0<A := panel_scale_pos hk i ht
  have a0 (j : ℕ) : 0<a j := mul_pos ap (pow_pos (panel_upper_positive hk i j) _)
  have wt (j : ℕ) : a j/((j:ℝ)+1)=A*panelWeight k i j := by unfold a panelWeight; ring
  obtain ⟨l,lt',tu⟩ := small_density_range hk i ht
  have rt : (ρ:ℝ)*((k-1:ℕ):ℝ)≤A := by
    simp only [ρ,countRate,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat,
      Real.coe_toNNReal t (l.le.trans lt'),A,panelScale]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (α:=ℝ) k))
      (Nat.cast_nonneg (α:=ℝ) (k-1))
    linarith only [h]
  have gap (j : ℕ) : |shock ρ u v j|≤a j*|d j| := by
    simp only [shock,u,v,productLaw_moment,abs_mul,abs_of_nonneg ρ.coe_nonneg]
    have p := abs_pow_sub_pow_le (a:=SurveyPropagation.moment x (j+1)) (b:=SurveyPropagation.moment y (j+1)) (n:=k-1)
    rw [abs_of_nonneg (moment_nonneg _ _),abs_of_nonneg (moment_nonneg _ _),show k-1-1=k-2 by omega] at p
    let z := max (SurveyPropagation.moment x (j+1)) (SurveyPropagation.moment y (j+1))
    have z0 : 0≤z := (moment_nonneg x _).trans (le_max_left _ _)
    have cz := pow_le_pow_left₀ z0 (max_le (panel_moment_bound hk i hx j) (panel_moment_bound hk i hy j)) (k-2)
    have c := mul_le_mul rt cz (pow_nonneg z0 _) ap.le
    have h := mul_le_mul_of_nonneg_right c (abs_nonneg (d j))
    apply (mul_le_mul_of_nonneg_left p ρ.coe_nonneg).trans
    dsimp only [a,z,d] at h ⊢
    linarith only [h]
  have term0 (j : ℕ) : 0≤panelWeight k i j*(d j)^2 := mul_nonneg (panel_weight_pos hk i j).le (sq_nonneg _)
  have sm : Summable fun j => panelWeight k i j*(d j)^2 := by
    apply Summable.of_nonneg_of_le term0 _ (panel_weight_summable hk i)
    intro j
    have upper (z : SurveyPropagation.Law) : SurveyPropagation.moment z (j+1)≤1 := by
      simpa [SurveyPropagation.moment] using moment_antitone z (Nat.zero_le (j+1))
    apply mul_le_of_le_one_right (panel_weight_pos hk i j).le
    apply (sq_le_one_iff_abs_le_one _).mpr
    dsimp only [d]; exact abs_le.mpr ⟨by linarith only [upper y,moment_nonneg x (j+1)],by linarith only [upper x,moment_nonneg y (j+1)]⟩
  let D := squaredDistance (panelWeight k i) x y
  have d0 : 0≤D := tsum_nonneg term0
  have q0 : 0≤panelFactor k := by rcases hk with rfl|rfl <;> norm_num [panelFactor]
  have input (N : ℕ) : (∑ j ∈ Finset.range N,a j/((j:ℝ)+1)*(d j)^2)≤A*D := by
    simp_rw [wt,mul_assoc,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sm.sum_le_tsum _ (fun j _ => term0 j)) ap.le
  apply Real.tsum_le_of_sum_range_le (fun j => mul_nonneg (panel_weight_pos hk i j).le (sq_nonneg _))
  intro N
  have pr := integrated_gram_bound ρ u v
    (finiteInverse_productLaw _ _ y (smallCarrier_cap hy).1) (finiteInverse_productLaw _ _ x (smallCarrier_cap hx).1)
    a d a0 q0 (mul_nonneg ap.le d0) (fun s => small_rate_frame hk i ht hy hx s) gap input (Finset.range N)
  simp only [wt,mul_assoc,←Finset.mul_sum] at pr
  apply le_of_mul_le_mul_left _ ap
  simpa only [Response.output_as_mean,ρ,u,v,D,mul_left_comm (panelFactor k^2) A] using pr

end SPA.Global
