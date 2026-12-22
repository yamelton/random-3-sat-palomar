module
public import SPAnalysis.FiniteSiteGrid
import all SPAnalysis.FiniteSiteGrid
public import SPAnalysis.SiteGridError
import all SPAnalysis.SiteGridError
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section


noncomputable section
open MeasureTheory
open scoped NNReal
namespace SurveyPropagation.Fourier

private theorem dyadic_exp (j : ℕ) : (2:ℝ)^j=Real.exp ((j:ℝ)*Real.log 2) := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]

set_option exponentiation.threshold 512 in
theorem right_error_numeric {v : ℝ} (hv : v≤8/5) :
    10*Real.exp v/(Real.exp (Real.pi*16)-1)+
      9*((32:ℝ)+1)*topTerm 32 64/64*Real.exp (-Real.pi*64) ≤ 1/10^18 := by
  have l := Real.log_two_lt_d9
  have g := Real.log_two_gt_d9
  have p := Real.pi_gt_three
  have amp : Real.exp v ≤ 8 := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,dyadic_exp]
    apply Real.exp_le_exp.mpr; push_cast; linarith only [g,hv]
  have den : (2:ℝ)^68 ≤ Real.exp (Real.pi*16) := by
    rw [dyadic_exp]; apply Real.exp_le_exp.mpr; push_cast; linarith only [p,l]
  have den' : (2:ℝ)^270 ≤ Real.exp (Real.pi*64) := by
    rw [dyadic_exp]; apply Real.exp_le_exp.mpr; push_cast; linarith only [p,l]
  have em : Real.exp (-Real.pi*64) ≤ ((2:ℝ)^270)⁻¹ := by
    rw [neg_mul,Real.exp_neg]; exact inv_anti₀ (by positivity) den'
  have da := div_le_div₀ (show 0≤(80:ℝ) by norm_num) (by linarith only [amp] : 10*Real.exp v≤80)
    (show 0<(2:ℝ)^68-1 by norm_num) (sub_le_sub_right den 1)
  have dpos : 0≤9*((32:ℝ)+1)*topTerm 32 64/64 := by unfold topTerm; positivity
  apply (add_le_add da (mul_le_mul_of_nonneg_left em dpos)).trans
  norm_num [topTerm,Nat.factorial]

/-- The discarded positive modes contribute only to the upper error.
This one-sided bound matches the lower trial-score check. -/
theorem finite_site_lower_32 (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (field : (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))≤8/5) :
    finiteSite (countRate k α) (productLaw (k-1) (by omega) x) 32 1024 16 - 1/10^18 ≤
      ∫ a,siteCost a.1 a.2 ∂(fields k hk α x:Measure Pair) := by
  let ρ := countRate k α
  let w := productLaw (k-1) (by omega) x
  let v := (ρ:ℝ)*∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(w:Measure Message)
  have lo := (site_grid_error_signed k hk α x 32 (D:=16) (by norm_num) hw).1
  have freq := finite_site_mesh_tail ρ w hw 32 1024 (D:=16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change -(10*Real.exp v/(Real.exp (Real.pi*16)-1)) ≤ _ - gridSite ρ w 32 16 at lo
  norm_num only [Nat.cast_ofNat,show (1024:ℝ)/16=64 by norm_num] at freq
  have low := (abs_le.mp freq).1
  have err := right_error_numeric (v:=v) field
  change finiteSite ρ w 32 1024 16-1/10^18 ≤ _
  linarith only [lo,low,err]

end SurveyPropagation.Fourier
