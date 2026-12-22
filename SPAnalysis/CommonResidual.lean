module
public import SPAnalysis.FiveCover
import all SPAnalysis.FiveCover
@[expose] public section


noncomputable section
open Set Filter
open scoped NNReal Topology

namespace SurveyPropagation

theorem selection_common_ge_five {k : ℕ} (hk : 5≤k) {η : ℝ → Law}
    (sel : isSelection k (by omega) η) {t : ℝ} (ht : t∈domain k) : Common.inClass k (η t) := by
  have m : MapsTo (update k (by omega) t.toNNReal) {x | Common.inClass k x} {x | Common.inClass k x} :=
    fun _ hx => Common.all_invariant hk ht hx
  exact (Common.closed_inClass k).mem_of_tendsto (sel t ht).1
    (Eventually.of_forall fun n => m.iterate n (Common.initial_mem k))

private theorem distance_scale (a : ℝ) (w : ℕ → ℝ) (x y : Law) :
    squaredDistance (fun j => a*w j) x y = a*squaredDistance w x y := by
  simp only [squaredDistance,mul_assoc,tsum_mul_left]

def residualCap (k : ℕ) (j : ℕ) : ℝ :=
  if k=5 then SPA.Global.fiveUpper j else Common.momentCap k j

def residualFactor (k : ℕ) : ℝ := if k=5 then 99/100 else Common.factor k

def residualWeight (k : ℕ) (j : ℕ) : ℝ := (residualCap k j)^(k-2)/((j:ℝ)+1)

private theorem five_rescale (ρ : ℝ≥0) :
    SPA.Global.fiveMetric ρ = fun j => ((ρ:ℝ)*4)*residualWeight 5 j := by
  funext j; simp only [SPA.Global.fiveMetric,SPA.Global.fiveWeight,residualWeight,residualCap]
  norm_num; ring

private theorem residual_weight_summable {k : ℕ} (hk : 5≤k) : Summable (residualWeight k) := by
  by_cases eqn : k=5
  · subst k
    have h := (SPA.Global.five_metric_summable 1).mul_left (1/4:ℝ)
    rw [five_rescale] at h
    convert h using 1; ext j; simp
  · have w : residualWeight k=Common.metricWeight k := by
      funext j; simp [residualWeight,residualCap,eqn,Common.metricWeight,Common.metricScale]
    rw [w]; exact Common.weight_summable (by omega)

private theorem residual_contraction {k : ℕ} (hk : 5≤k) {t : ℝ} (ht : t∈domain k) {x y : Law}
    (hx : Common.inClass k x) (hy : Common.inClass k y) :
    squaredDistance (residualWeight k) (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y)
      ≤ (residualFactor k)^2*squaredDistance (residualWeight k) x y := by
  by_cases eqn : k=5
  · subst k
    obtain ⟨data⟩ := SPA.Global.verified_five_tests
    have h := SPA.Global.five_contraction data ht hx hy
    dsimp only at h
    rw [five_rescale,distance_scale,distance_scale] at h
    have tp := Real.toNNReal_pos.mpr (density_pos 5 (by decide) t ht)
    have pos : 0<(countRate 5 t.toNNReal:ℝ)*4 := by unfold countRate; positivity
    apply le_of_mul_le_mul_left _ pos
    rw [show residualFactor 5=99/100 by rfl]
    linarith only [h]
  · have w : residualWeight k=Common.metricWeight k := by
      funext j; simp [residualWeight,residualCap,eqn,Common.metricWeight,Common.metricScale]
    have dist (z u : Law) : squaredDistance (Common.gramWeight k) z u =
        Common.amplitude k*squaredDistance (residualWeight k) z u := by
      rw [w]; exact distance_scale (Common.amplitude k) (Common.metricWeight k) z u
    have h := Common.contraction_at_factor (by omega : 6≤k) ht hx hy
    rw [dist,dist] at h
    apply le_of_mul_le_mul_left _ (Common.density_rate k (by omega) ht).1
    rw [residualFactor,if_neg eqn]; linarith only [h]

/-- The score of the selected limit is at most the score of a common-class
trial plus the squared residual with its actual contraction factor. -/
theorem selected_gap_from_residual {k : ℕ} (hk : 5≤k) {t : ℝ} (ht : t∈domain k)
    {η : ℝ → Law} (sel : isSelection k (by omega) η) {x : Law} (hx : Common.inClass k x) :
    selectedScore k (by omega) η t - score k (by omega) t.toNNReal x ≤
      ((k:ℝ)*((k-1:ℕ):ℝ)/2*(t.toNNReal:ℝ))/(1-residualFactor k)*
        squaredDistance (residualWeight k) (update k (by omega) t.toNNReal x) x := by
  have bounds : 0≤residualFactor k ∧ residualFactor k<1 := by
    by_cases eqn : k=5
    · norm_num [residualFactor,eqn]
    · rw [residualFactor,if_neg eqn]
      exact ⟨Common.common_factor_nonneg (by omega),(Common.factor_bound (by omega : 6≤k)).trans (by norm_num)⟩
  have cap (y : Law) (hy : Common.inClass k y) (j : ℕ) : moment y (j+1)≤residualCap k j := by
    by_cases eqn : k=5
    · subst k; exact SPA.Global.five_upper_caps hy j
    · simpa only [residualCap,if_neg eqn] using Common.class_cap hy j
  have w : (fun j : ℕ => (residualCap k j)^(k-2)/((j+1:ℕ):ℝ))=residualWeight k := by
    funext j; simp only [Nat.cast_add_one,residualWeight]
  have pr := trial_residual_budget_k k (by omega) t.toNNReal {y | Common.inClass k y} (residualCap k)
    (w ▸ residual_weight_summable hk) (fun y hy => ⟨hy.2.2.1,cap y hy⟩)
    (η t) (selection_common_ge_five hk sel ht) (sel t ht).2.1
    (fun _ hy => Common.all_invariant hk ht hy) (fun y hy z hz s => Common.mixed_mem k y z s hy hz)
    (residualFactor k) bounds.1 bounds.2
    (by dsimp only; rw [w]; exact fun _ hu _ hv => residual_contraction hk ht hu hv) x hx
  rw [w] at pr; exact pr

end SurveyPropagation
