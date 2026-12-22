module
public import SPAnalysis.FiniteResponseGaps
import all SPAnalysis.FiniteResponseGaps
public import SPAnalysis.LargeCover
import all SPAnalysis.LargeCover
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace SurveyPropagation.Response

private def sharpBudget (k : ℕ) : ℝ :=
  let Z := 2*Common.p k
  Z*(2*(1/2:ℝ)^(k-2))+(1/4+2*Z)*(6*(Common.b k 2)^(k-2))+2*tailBudget k

private theorem numeric_budget {k : ℕ} (lo : 11 ≤ k) (hi : k ≤ 15) :
    (7/20:ℝ)*(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^k*sharpBudget k ≤ 9/10 := by
  interval_cases k <;> norm_num [sharpBudget,tailBudget,Common.b,Common.epsilon,Common.p]

private theorem rate_bound {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k) :
    (countRate k t.toNNReal:ℝ)*((k-1:ℕ):ℝ) ≤ (7/20)*(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^k := by
  have top := ht.2
  rw [rightDensity,if_neg (by omega : k≠3)] at top
  have tpos := density_pos k (by omega) t ht
  have hl : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  have tl := top.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have rt : (countRate k t.toNNReal:ℝ) = (k:ℝ)*t/2 := by simp [countRate,max_eq_left tpos.le]
  rw [rt]
  calc
    _ ≤ (k:ℝ)*((2:ℝ)^k*(7/10))/2*((k-1:ℕ):ℝ) := by gcongr
    _ = _ := by ring

theorem medium_contraction {k : ℕ} (hk : 11 ≤ k) (ku : k ≤ 15) {t : ℝ} (ht : t ∈ domain k)
    {x y : Law} (hx : Common.inClass k x) (hy : Common.inClass k y) :
    squaredDistance weight (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y) ≤
      (81/100:ℝ)*squaredDistance weight x y := by
  let m := ((k-1:ℕ):ℝ)
  let ρ := countRate k t.toNNReal
  let u := productLaw (k-1) (by omega) y
  let v := productLaw (k-1) (by omega) x
  let D := momentDistance weight x y
  let Z := 2*Common.p k
  let A := 2*(1/2:ℝ)^(k-2)
  let B := 6*(Common.b k 2)^(k-2)
  let C := tailBudget k
  have d0 : 0 ≤ D := Real.sqrt_nonneg _
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have a0 : 0 ≤ A := by dsimp [A]; positivity
  have p0 : 0 ≤ Z := by dsimp [Z,Common.p]; positivity
  have b0 : 0 ≤ B := mul_nonneg (by norm_num) (pow_nonneg (Common.b_nonneg (by omega) _) _)
  have c0 : 0 ≤ C := by
    have b3 := Common.b_nonneg (by omega : 1 ≤ 3) k
    have b4 := Common.b_nonneg (by omega : 1 ≤ 4) k
    have b5 := Common.b_nonneg (by omega : 1 ≤ 5) k
    dsimp [C,tailBudget]; positivity
  have full : (ρ:ℝ)*m*(Z*A+(1/4+2*Z)*B+2*C) ≤ 9/10 := by
    exact (mul_le_mul_of_nonneg_right (rate_bound (by omega) ht) (by positivity : 0 ≤ Z*A+(1/4+2*Z)*B+2*C)).trans (numeric_budget hk ku)
  obtain ⟨first,second,rest⟩ := finite_gaps (by omega : 6 ≤ k) hx hy
  change gap u v 1 ≤ m*D*A at first
  change gap u v 2 ≤ m*D*B at second
  change gapAfter u v 3 ≤ m*D*C at rest
  have each (r : ℕ) (hr : 0 < r) :
      |moment (update k (by omega) t.toNNReal x) r-moment (update k (by omega) t.toNNReal y) r| ≤ (r:ℝ)*((9/10)*D) := by
    have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
    have NN := NNReal.coe_nonneg ρ
    rw [output_as_mean,output_as_mean]
    apply (sharp_output ρ u v (finiteInverse_productLaw _ _ y hy.2.2.1) (finiteInverse_productLaw _ _ x hx.2.2.1)
      (mixed_at (by omega) ht hx hy) r).trans
    calc
      _ ≤ (ρ:ℝ)*((r:ℝ)*Z*(m*D*A)+(r:ℝ)*(1/4+2*Z)*(m*D*B)+2*(m*D*C)) := by
        apply mul_le_mul_of_nonneg_left _ NN
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left first (by positivity))
          (mul_le_mul_of_nonneg_left second (by positivity))) (mul_le_mul_of_nonneg_left rest (by norm_num))
      _ ≤ (r:ℝ)*D*((ρ:ℝ)*m*(Z*A+(1/4+2*Z)*B+2*C)) := by
        have gain := mul_le_mul_of_nonneg_right rr (mul_nonneg (mul_nonneg (mul_nonneg NN m0) d0) c0)
        linarith only [gain]
      _ ≤ (r:ℝ)*D*(9/10) := mul_le_mul_of_nonneg_left full (by positivity)
      _ = _ := by ring
  have out := sum_output (update k (by omega) t.toNNReal x) (update k (by omega) t.toNNReal y)
    (c0 := show 0 ≤ (9/10:ℝ)*D by positivity) each
  have nn : 0 ≤ squaredDistance weight x y := tsum_nonneg fun j => mul_nonneg (weight_pos j).le (sq_nonneg _)
  have eqn : D^2=squaredDistance weight x y := Real.sq_sqrt nn
  exact out.trans_eq (by rw [mul_pow,eqn]; ring)

end SurveyPropagation.Response

namespace SurveyPropagation

private theorem positive_in_common {k : ℕ} (hk : 2 < k) {x : Law} (hx : Common.inClass k x) :
    0 < moment x 1 := by
  have hp : Common.p k < 1 := pow_lt_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega)
  exact (by linarith only [hp] : 0 < (1-Common.p k)/2).trans_le hx.1

private def mediumPanel {k : ℕ} (hk : 11 ≤ k) (ku : k ≤ 15) {t : ℝ} (ht : t ∈ domain k) : PanelData k (by omega) t where
  carrier := {x | Common.inClass k x}
  compact := Common.compact_inClass k
  N := 0
  entry := Common.initial_mem k
  invariant := fun _ hx => Common.large_invariant (by omega) ht hx
  q := 81/100
  q_nonneg := by norm_num
  q_lt_one := by norm_num
  w := Response.weight
  w_pos := Response.weight_pos
  summable := Response.weight_summable
  contraction := fun _ hx _ hy => Response.medium_contraction hk ku ht hx hy
  finite := fun _ hx => hx.2.2.1
  mean_pos := fun _ hx => positive_in_common (by omega) hx

private def mediumRegion {k : ℕ} (hk : 11 ≤ k) (ku : k ≤ 15) : RegionalPanel k (by omega) where
  region := domain k
  closed := isClosed_Icc
  convex := convex_Icc _ _
  carrier := {x | Common.inClass k x}
  compact := Common.compact_inClass k
  M := 11/4
  cap := fun _ hx => hx.2.2
  panel := fun _ ht => ⟨mediumPanel hk ku ht,rfl⟩
  ascent := fun t ht x hx hu => score_strict_ascent k (by omega) t.toNNReal
    (Real.toNNReal_pos.mpr (density_pos k (by omega) t ht)) x hx.2.2.1 hu
  fixed_convex := fun x hx => score_strictConvexOn_density k (by omega) x hx.2.2.1
    (positive_in_common (by omega) hx) (domain k) (convex_Icc _ _) (fun t ht => density_pos k (by omega) t ht)

theorem families_ge_eleven {k : ℕ} (hk : 11 ≤ k) :
    ∃ (n : ℕ) (P : Fin n → RegionalPanel k (by omega)), (⋃ i, (P i).region)=domain k := by
  by_cases ku : 16 ≤ k
  · exact families_ge_sixteen ku
  · refine ⟨1,fun _ => mediumRegion hk (by omega),?_⟩
    ext t; constructor
    · intro ht; obtain ⟨i,hi⟩ := mem_iUnion.mp ht; exact hi
    · intro ht; exact mem_iUnion.mpr ⟨(0 : Fin 1),ht⟩

theorem convergence_and_zero_ge_eleven (k : ℕ) (hk : 11 ≤ k) :
    ∃ (η : ℝ → Law) (a : ℝ), isSelection k (by omega) η ∧ a ∈ Ioo (bracket k).1 (bracket k).2 ∧
      selectedScore k (by omega) η a=0 ∧ ∀ t ∈ domain k, selectedScore k (by omega) η t=0 → t=a :=
  convergence_and_zero_at k (by omega) (families_ge_eleven hk) (Common.large_signs hk)

end SurveyPropagation
