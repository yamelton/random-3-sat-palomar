module
public import SPAnalysis.LargeResponseGaps
import all SPAnalysis.LargeResponseGaps
public import SPAnalysis.GeometricCost
import all SPAnalysis.GeometricCost
public import SPAnalysis.CommonInvariance
import all SPAnalysis.CommonInvariance
public import SPAnalysis.Global
import all SPAnalysis.Global
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace SurveyPropagation.Response

theorem mixed_at {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k) {x y : Law}
    (hx : Common.inClass k x) (hy : Common.inClass k y) (s : Icc (0:ℝ) 1) :
    let ρ := (countRate k t.toNNReal : ℝ)
    let u := productLaw (k-1) (by omega) y
    let v := productLaw (k-1) (by omega) x
    Real.exp (-ρ*moment (mixedWarnings u v s) 1) ≤ 2*Common.p k := by
  let ρ := (countRate k t.toNNReal : ℝ)
  let X := (moment x 1)^(k-1)
  let Y := (moment y 1)^(k-1)
  have ex := Common.mean_factor_bound (by omega : 8 ≤ k) ht hx
  have ey := Common.mean_factor_bound (by omega : 8 ≤ k) ht hy
  have lx : 0 ≤ ρ := NNReal.coe_nonneg _
  have p0 : 0 ≤ Common.p k := by unfold Common.p; positivity
  dsimp only
  rw [mixedWarnings_moment,productLaw_moment,productLaw_moment]
  change Real.exp (-ρ*((1-(s:ℝ))*Y+(s:ℝ)*X)) ≤ _
  have upper : (4/3:ℝ)*Common.p k ≤ 2*Common.p k := by linarith only [p0]
  rcases le_total X Y with h|h
  · apply ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr lx))).trans ex).trans upper
    nlinarith only [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr h)]
  · apply ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr lx))).trans ey).trans upper
    nlinarith only [mul_nonneg s.2.1 (sub_nonneg.mpr h)]

private theorem amplitude_bound {k : ℕ} (hk : 16 ≤ k) {t : ℝ} (ht : t ∈ domain k) :
    (countRate k t.toNNReal:ℝ)*((k-1:ℕ):ℝ) ≤ (k:ℝ)^2*(2:ℝ)^k/2 := by
  have top := ht.2
  rw [rightDensity,if_neg (by omega : k≠3)] at top
  have tpos := density_pos k (by omega) t ht
  have tl := top.trans (mul_le_of_le_one_right (by positivity) (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9]))
  have rt : (countRate k t.toNNReal:ℝ) = (k:ℝ)*t/2 := by simp [countRate,max_eq_left tpos.le]
  have ml : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  rw [rt]
  calc
    _ ≤ ((k:ℝ)*(2:ℝ)^k/2)*(k:ℝ) := mul_le_mul (by gcongr) ml (by positivity) (by positivity)
    _ = _ := by ring

/-- The actual nonlinear update contracts a summable weighted moment norm
on the full common class for k ≥ 16. -/
theorem large_contraction {k : ℕ} (hk : 16 ≤ k) {t : ℝ} (ht : t ∈ domain k) {x y : Law}
    (hx : Common.inClass k x) (hy : Common.inClass k y) :
    squaredDistance weight (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y) ≤
      (9/16:ℝ)*squaredDistance weight x y := by
  let m := ((k-1:ℕ):ℝ)
  let ρ := countRate k t.toNNReal
  let u := productLaw (k-1) (by omega) y
  let v := productLaw (k-1) (by omega) x
  let D := momentDistance weight x y
  let A := 4*Common.p k*(1/2:ℝ)^(k-2)
  let B := 6*(13/50:ℝ)^(k-2)+2*(13/100:ℝ)^(k-6)
  have D0 : 0 ≤ D := Real.sqrt_nonneg _
  have m0 : 0 ≤ m := by dsimp [m]; positivity
  have p0 : 0 ≤ Common.p k := by unfold Common.p; positivity
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨j1,j2⟩ := common_gaps hk hx hy
  change |moment v 1-moment u 1| ≤ 2*m*D*(1/2:ℝ)^(k-2) at j1
  change tailGap u v ≤ m*D*B at j2
  have C : (ρ:ℝ)*m*(A+2*B) ≤ 3/4 := by
    have h := mul_le_mul_of_nonneg_right (amplitude_bound hk ht) (add_nonneg A0 (by positivity : 0 ≤ 2*B))
    exact (h.trans_eq (normalized_cost k).symm).trans (largeCost_bound hk)
  have each (r : ℕ) (hr : 0 < r) :
      |moment (update k (by omega) t.toNNReal x) r-moment (update k (by omega) t.toNNReal y) r| ≤ (r:ℝ)*((3/4)*D) := by
    have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
    have NN := NNReal.coe_nonneg ρ
    rw [output_as_mean,output_as_mean]
    apply (output_estimate ρ u v (finiteInverse_productLaw _ _ y hy.2.2.1)
      (finiteInverse_productLaw _ _ x hx.2.2.1) (mixed_at (by omega) ht hx hy) r).trans
    calc
      _ ≤ (ρ:ℝ)*((r:ℝ)*(2*Common.p k)*(2*m*D*(1/2:ℝ)^(k-2))+2*(m*D*B)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left j1 (by positivity))
          (mul_le_mul_of_nonneg_left j2 (by norm_num))) NN
      _ ≤ (r:ℝ)*D*((ρ:ℝ)*m*(A+2*B)) := by
        have gain := mul_le_mul_of_nonneg_right rr (mul_nonneg (mul_nonneg (mul_nonneg NN m0) D0) B0)
        dsimp only [A]; linarith only [gain]
      _ ≤ (r:ℝ)*D*(3/4) := mul_le_mul_of_nonneg_left C (by positivity)
      _ = _ := by ring
  have M := sum_output (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y) (c0 := show 0 ≤ (3/4:ℝ)*D by positivity) each
  have nn : 0 ≤ squaredDistance weight x y := tsum_nonneg fun j => mul_nonneg (weight_pos j).le (sq_nonneg _)
  have eqn : D^2 = squaredDistance weight x y := Real.sq_sqrt nn
  exact M.trans_eq (by rw [mul_pow,eqn]; ring)

end SurveyPropagation.Response
