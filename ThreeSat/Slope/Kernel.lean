module
public import ThreeSat.Mellin.Site
import all ThreeSat.Mellin.Site
@[expose] public section


/-! The second divided difference of the exponential. -/
open Set Filter Finset Real MeasureTheory
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Mellin


def kernel (x y t : ℝ) := (1-t)*exp (y+t*(x-y))
def slope (x y : ℝ) := 2*∫ t in (0:ℝ)..1, kernel x y t

theorem continuous (x y : ℝ) : Continuous (kernel x y) := by
  unfold kernel; fun_prop

theorem slope_mono {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    slope x y ≤ slope u v := by
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    ((continuous x y).intervalIntegrable _ _) ((continuous u v).intervalIntegrable _ _) ?_)
      (by norm_num)
  intro t ht
  have he := sub_nonneg.mpr ht.2
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) he
  linarith only [mul_le_mul_of_nonneg_left hx ht.1,mul_le_mul_of_nonneg_left hy he]

theorem slope_pos (x y : ℝ) : 0 ≤ slope x y := by
  refine mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg zero_le_one (fun t ht => ?_))
  exact mul_nonneg (sub_nonneg.mpr ht.2) (exp_pos _).le

theorem primitive (x y t : ℝ) :
    HasDerivAt (fun s => exp (y+s*(x-y))*(1+(1-s)*(x-y)))
      ((x-y)^2*kernel x y t) t := by
  have he := (((hasDerivAt_id' t).mul_const (x-y)).const_add y).exp
  have hd := (((hasDerivAt_id' t).const_sub 1).mul_const (x-y)).const_add 1
  convert he.mul hd using 1
  unfold kernel; ring


theorem gap_slope (x y : ℝ) :
    gap x y = slope x y * (x-y)^2/2 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun t _ => primitive x y t)
    ((continuous_const.mul (continuous x y)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,one_mul,sub_self,zero_mul,add_zero,mul_one,
    add_zero,sub_zero,one_mul,show y+(x-y)=x by ring] at he
  unfold slope gap
  linarith only [he]

theorem same (x : ℝ) : slope x x = exp x := by
  have hd (t : ℝ) : HasDerivAt (fun s => s-s^2/2) (1-t) t := by
    convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    norm_num
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun t _ => hd t)
    ((continuous_const.sub continuous_id').intervalIntegrable _ _)
  simp only [slope,kernel,sub_self,mul_zero,add_zero,intervalIntegral.integral_mul_const,he]
  ring

def ratio (h : ℝ) := if h=0 then 1 else 2*(1-(1+h)*exp (-h))/h^2

theorem slope_ratio (x h : ℝ) : slope x (x-h) = exp x * ratio h := by
  by_cases he : h=0
  · simp [he,ratio,same]
  have hw := gap_slope x (x-h)
  rw [gap,sub_sub_cancel,sub_eq_add_neg x h,exp_add] at hw
  rw [ratio,if_neg he,← mul_div_assoc,eq_div_iff (pow_ne_zero _ he)]
  rw [sub_eq_add_neg x h]
  linarith only [hw]

theorem price_bound {x y g h : ℝ} (hx : x ≤ g) (hy : y ≤ g-h) (hg : g ≤ 0) (hh : 0 ≤ h) :
    slope x y ≤ min 1 (exp g*ratio h) := by
  rw [← slope_ratio]
  have he := slope_mono hx hy
  exact le_min (he.trans ((slope_mono le_rfl (sub_le_self g hh)).trans
    ((same g).trans_le (exp_le_one_iff.mpr hg)))) he

end ThreeSat.Slope
