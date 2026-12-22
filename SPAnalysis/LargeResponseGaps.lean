module
public import SPAnalysis.ResponseMetric
import all SPAnalysis.ResponseMetric
public import SPAnalysis.FieldResponse
import all SPAnalysis.FieldResponse
public import SPAnalysis.InverseCaps
import all SPAnalysis.InverseCaps
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace SurveyPropagation.Response

private theorem upper_at {k : ℕ} (hk : 16 ≤ k) {x : Law} (hx : Common.inClass k x) :
    moment x 1 ≤ 1/2 ∧ moment x 2 ≤ 13/50 ∧ ∀ h : ℕ, 3 ≤ h → moment x h ≤ 13/100 := by
  have mono (h : ℕ) (hh : 1 ≤ h) : Common.b k h ≤ Common.b 16 h := by
    clear hx
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (Common.cap_step (by omega) hh).trans ih
  refine ⟨by simpa [Common.b] using hx.2.1 1 le_rfl, (hx.2.1 2 (by omega)).trans ((mono 2 (by omega)).trans ?_),?_⟩
  · norm_num [Common.b,Common.epsilon,Common.p]
  · intro h hh
    exact (moment_antitone x hh).trans ((hx.2.1 3 (by omega)).trans ((mono 3 (by omega)).trans (by norm_num [Common.b,Common.epsilon,Common.p])))

private theorem inverse_at {k : ℕ} {x : Law} (hx : Common.inClass k x) (i : ℕ) :
    moment x (i+3) ≤ 1/((i:ℝ)+3) := by
  have h := simple_inverse_moment x hx.2.2.1 (i+2) (by omega)
  push_cast at h
  refine h.trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hb : inverseMoment x-1 ≤ 2 := by linarith only [hx.2.2.2]
  nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (i:ℝ)+3)]

private def warning (k : ℕ) (hk : 2 < k) (x : Law) : Law := productLaw (k-1) (by omega) x

private theorem compare_order {k : ℕ} (hk : 2 < k) (x y : Law) (j : ℕ) :
    |moment (warning k hk x) (j+1)-moment (warning k hk y) (j+1)| ≤
      ((k-1:ℕ):ℝ)*orderScale j*momentDistance weight x y*
        (max (moment x (j+1)) (moment y (j+1)))^(k-2) := by
  unfold warning
  rw [productLaw_moment,productLaw_moment]
  have h := abs_pow_sub_pow_le (a := moment x (j+1)) (b := moment y (j+1)) (n := k-1)
  rw [abs_of_nonneg (moment_nonneg x _),abs_of_nonneg (moment_nonneg y _)] at h
  have mx := (moment_nonneg x (j+1)).trans (le_max_left _ (moment y (j+1)))
  apply h.trans
  rw [show k-1-1=k-2 by omega]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg mx _)
  linarith only [mul_le_mul_of_nonneg_right (coordinate x y j) (by positivity : 0 ≤ ((k-1:ℕ):ℝ))]

theorem order_comparison {k : ℕ} (hk : 2 < k) (x y : Law) (j : ℕ) :
    |moment (productLaw (k-1) (by omega) x) (j+1)-moment (productLaw (k-1) (by omega) y) (j+1)| ≤
      ((k-1:ℕ):ℝ)*orderScale j*momentDistance weight x y*
        (max (moment x (j+1)) (moment y (j+1)))^(k-2) :=
  compare_order hk x y j

theorem common_gaps {k : ℕ} (hk : 16 ≤ k) {x y : Law} (hx : Common.inClass k x) (hy : Common.inClass k y) :
    let m := ((k-1:ℕ):ℝ)
    let u := productLaw (k-1) (by omega) y
    let v := productLaw (k-1) (by omega) x
    let D := momentDistance weight x y
    |moment v 1-moment u 1| ≤ 2*m*D*(1/2:ℝ)^(k-2) ∧
    tailGap u v ≤ m*D*(6*(13/50:ℝ)^(k-2)+2*(13/100:ℝ)^(k-6)) := by
  let m := ((k-1:ℕ):ℝ)
  let D := momentDistance weight x y
  let u := warning k (by omega) y
  let v := warning k (by omega) x
  change |moment v 1-moment u 1| ≤ 2*m*D*(1/2:ℝ)^(k-2) ∧ tailGap u v ≤ _
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have cap := upper_at hk hx
  have cap' := upper_at hk hy
  have head (j : ℕ) {U : ℝ} (up : moment x (j+1) ≤ U) (up' : moment y (j+1) ≤ U) :
      |moment v (j+1)-moment u (j+1)| ≤ m*orderScale j*D*U^(k-2) := by
    apply (compare_order (by omega : 2 < k) x y j).trans
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((moment_nonneg x _).trans (le_max_left _ _)) (max_le up up') _)
    exact mul_nonneg (mul_nonneg hm (by unfold orderScale; positivity)) hd
  constructor
  · have h := head 0 cap.1 cap'.1
    norm_num only [orderScale,Nat.cast_zero,zero_add,one_mul,Nat.zero_add] at h
    linarith only [h]
  · have h2 := head 1 cap.2.1 cap'.2.1
    norm_num [orderScale] at h2
    have ht (i : ℕ) : |moment v (i+3)-moment u (i+3)| ≤ (2*m*D*(13/100:ℝ)^(k-6))*tower i := by
      let h := (i:ℝ)+3
      have ph : 0 < h := by dsimp [h]; positivity
      let M := max (moment x (i+3)) (moment y (i+3))
      have m0 : 0 ≤ M := (moment_nonneg x _).trans (le_max_left _ _)
      have ma : M ≤ 13/100 := max_le (cap.2.2 _ (by omega)) (cap'.2.2 _ (by omega))
      have mb : M ≤ 1/h := max_le (inverse_at hx _) (inverse_at hy _)
      have mp : M^(k-2) ≤ (13/100:ℝ)^(k-6)*(1/h)^4 := by
        rw [show k-2=(k-6)+4 by omega,pow_add]
        exact mul_le_mul (pow_le_pow_left₀ m0 ma _) (pow_le_pow_left₀ m0 mb _)
          (pow_nonneg m0 _) (by positivity)
      have ord : orderScale (i+2) ≤ 2*h^2 := by
        unfold orderScale h; push_cast; nlinarith only [sq_nonneg (i:ℝ),Nat.cast_nonneg (α := ℝ) i]
      have ord0 : 0 ≤ orderScale (i+2) := by unfold orderScale; positivity
      have comp := compare_order (by omega : 2 < k) x y (i+2)
      change _ ≤ m*orderScale (i+2)*D*M^(k-2) at comp
      apply comp.trans
      calc
        _ ≤ m*(2*h^2)*D*((13/100:ℝ)^(k-6)*(1/h)^4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ord hm) hd) mp (pow_nonneg m0 _)
            (mul_nonneg (mul_nonneg hm (by positivity)) hd)
        _ = (2*m*D*(13/100:ℝ)^(k-6))*(1/h^2) := by field_simp [ph.ne']
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply one_div_le_one_div_of_le (by positivity : 0 < ((i:ℝ)+2)^2)
          unfold h; gcongr <;> linarith
    have hu := finiteInverse_productLaw (k-1) (by omega) y hy.2.2.1
    have hv := finiteInverse_productLaw (k-1) (by omega) x hx.2.2.1
    have sm := tailGap_summable u v hu hv
    have sm' := (summable_nat_add_iff 1).mpr sm
    have split := sm.sum_add_tsum_nat_add 1
    have tt := sm'.tsum_le_tsum ht (tower_sum.1.mul_left (2*m*D*(13/100:ℝ)^(k-6)))
    rw [tsum_mul_left] at tt
    have tt' := tt.trans (mul_le_of_le_one_right (by positivity) tower_sum.2)
    change _ = tailGap u v at split
    rw [←split,Finset.sum_range_one]
    linarith only [tt',h2]

end SurveyPropagation.Response
