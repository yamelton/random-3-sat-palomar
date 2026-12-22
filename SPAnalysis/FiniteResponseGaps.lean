module
public import SPAnalysis.SharpFieldResponse
import all SPAnalysis.SharpFieldResponse
public import SPAnalysis.LargeResponseGaps
import all SPAnalysis.LargeResponseGaps
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace SurveyPropagation.Response

def tailBudget (k : ℕ) : ℝ :=
  12*(Common.b k 3)^(k-2)+20*(Common.b k 4)^(k-2)+2*(Common.b k 5)^(k-6)

theorem finite_gaps {k : ℕ} (hk : 6 ≤ k) {x y : Law} (hx : Common.inClass k x) (hy : Common.inClass k y) :
    let m := ((k-1:ℕ):ℝ)
    let u := productLaw (k-1) (by omega) y
    let v := productLaw (k-1) (by omega) x
    let D := momentDistance weight x y
    (gap u v 1 ≤ m*D*(2*(1/2:ℝ)^(k-2))) ∧
    (gap u v 2 ≤ m*D*(6*(Common.b k 2)^(k-2))) ∧
    gapAfter u v 3 ≤ m*D*tailBudget k := by
  let m := ((k-1:ℕ):ℝ)
  let D := momentDistance weight x y
  let u := productLaw (k-1) (by omega) y
  let v := productLaw (k-1) (by omega) x
  change gap u v 1 ≤ m*D*_ ∧ gap u v 2 ≤ m*D*_ ∧ gapAfter u v 3 ≤ m*D*tailBudget k
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have d0 : 0 ≤ D := Real.sqrt_nonneg _
  have ord0 (j : ℕ) : 0 ≤ orderScale j := by unfold orderScale; positivity
  have head (j : ℕ) : gap u v (j+1) ≤ m*D*(orderScale j*(Common.b k (j+1))^(k-2)) := by
    have val := order_comparison (by omega : 2 < k) x y j
    change gap u v (j+1) ≤ m*orderScale j*D*(max (moment x (j+1)) (moment y (j+1)))^(k-2) at val
    apply val.trans
    rw [show m*D*(orderScale j*(Common.b k (j+1))^(k-2))=m*orderScale j*D*(Common.b k (j+1))^(k-2) by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((moment_nonneg x _).trans (le_max_left _ _))
        (max_le (hx.2.1 _ (by omega)) (hy.2.1 _ (by omega))) _)
      (mul_nonneg (mul_nonneg m0 (ord0 j)) d0)
  have h1 := head 0
  have h2 := head 1
  have h3 := head 2
  have h4 := head 3
  norm_num [orderScale,Common.b] at h1
  norm_num [orderScale] at h2 h3 h4
  refine ⟨h1,h2,?_⟩
  have inv {a : Law} (ha : Common.inClass k a) (i : ℕ) : moment a (i+5) ≤ 1/((i:ℝ)+5) := by
    have lower := simple_inverse_moment a ha.2.2.1 (i+4) (by omega)
    push_cast at lower
    refine lower.trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
    have hb : inverseMoment a-1 ≤ 2 := by linarith only [ha.2.2.2]
    nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (i:ℝ)+5)]
  have U0 := Common.b_nonneg (by omega : 1 ≤ 5) k
  have tail (i : ℕ) : gap u v (i+5) ≤ (2*m*D*(Common.b k 5)^(k-6))*tower i := by
    let h := (i:ℝ)+5
    have ph : 0 < h := by dsimp [h]; positivity
    let M := max (moment x (i+5)) (moment y (i+5))
    have ma : M ≤ Common.b k 5 := max_le ((moment_antitone x (by omega)).trans (hx.2.1 5 (by omega)))
      ((moment_antitone y (by omega)).trans (hy.2.1 5 (by omega)))
    have mb : M ≤ 1/h := max_le (inv hx i) (inv hy i)
    have mpos : 0 ≤ M := (moment_nonneg x _).trans (le_max_left _ _)
    have mp : M^(k-2) ≤ (Common.b k 5)^(k-6)*(1/h)^4 := by
      rw [show k-2=(k-6)+4 by omega,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ mpos ma _) (pow_le_pow_left₀ mpos mb _) (pow_nonneg mpos _) (pow_nonneg U0 _)
    have ord : orderScale (i+4) ≤ 2*h^2 := by
      unfold orderScale h; push_cast; nlinarith only [sq_nonneg (i:ℝ),Nat.cast_nonneg (α := ℝ) i]
    have comp := order_comparison (by omega : 2 < k) x y (i+4)
    change gap u v (i+5) ≤ m*orderScale (i+4)*D*M^(k-2) at comp
    apply comp.trans
    calc
      _ ≤ m*(2*h^2)*D*((Common.b k 5)^(k-6)*(1/h)^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ord m0) d0) mp (pow_nonneg mpos _)
          (mul_nonneg (mul_nonneg m0 (by positivity)) d0)
      _ = (2*m*D*(Common.b k 5)^(k-6))*(1/h^2) := by field_simp [ph.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply one_div_le_one_div_of_le (by positivity : 0 < ((i:ℝ)+2)^2)
        dsimp [h]; gcongr <;> linarith
  have hu := finiteInverse_productLaw (k-1) (by omega) y hy.2.2.1
  have hv := finiteInverse_productLaw (k-1) (by omega) x hx.2.2.1
  have sm := gap_summable u v hu hv 3
  have tp := ((summable_nat_add_iff 2).mpr sm).tsum_le_tsum tail (tower_sum.1.mul_left _)
  rw [tsum_mul_left] at tp
  have smal := tp.trans (mul_le_of_le_one_right (by positivity) tower_sum.2)
  have split := sm.sum_add_tsum_nat_add 2
  change _ = gapAfter u v 3 at split
  rw [←split,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  dsimp only [tailBudget]
  linarith only [h3,h4,smal]

end SurveyPropagation.Response
