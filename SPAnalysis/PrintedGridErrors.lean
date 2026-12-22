module
public import SPAnalysis.FiniteMomentGrid
import all SPAnalysis.FiniteMomentGrid
public import SPAnalysis.FiniteSiteGrid
import all SPAnalysis.FiniteSiteGrid
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section


noncomputable section
open MeasureTheory
open scoped NNReal
namespace SurveyPropagation.Fourier

private theorem exp_dyadic {x : ℝ} {j : ℕ} (h : (j:ℝ)*Real.log 2 ≤ x) :
    (2:ℝ)^j ≤ Real.exp x := by
  have e : Real.exp ((j:ℝ)*Real.log 2)=(2:ℝ)^j := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [←e]; exact Real.exp_le_exp.mpr h

theorem exp_bounds {v : ℝ} (h : v≤8/5) :
    Real.exp v ≤ 8 ∧ (2:ℝ)^72 ≤ Real.exp (Real.pi*16) ∧
    Real.exp (-(Real.pi/2)*64) ≤ ((2:ℝ)^144)⁻¹ ∧
    Real.exp (-Real.pi*64) ≤ ((2:ℝ)^288)⁻¹ := by
  have l := Real.log_two_lt_d9
  have p := Real.pi_gt_d2
  have e : Real.exp (3*Real.log 2)=(8:ℝ) := by
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]; norm_num
  refine ⟨e ▸ Real.exp_le_exp.mpr (by linarith only [h,Real.log_two_gt_d9]),exp_dyadic ?_,?_,?_⟩
  · norm_num; linarith only [l,p]
  · rw [neg_mul,Real.exp_neg]
    apply inv_anti₀ (by positivity) (exp_dyadic ?_)
    norm_num; linarith only [l,p]
  · rw [neg_mul,Real.exp_neg]
    apply inv_anti₀ (by positivity) (exp_dyadic ?_)
    norm_num; linarith only [l,p]

set_option exponentiation.threshold 512 in
private theorem moment_fixed_error (r : ℕ) (small : r<256) {v : ℝ} (h : v≤8/5) :
    4*(((r:ℝ)+1)/2+7)*Real.exp v/(Real.exp (Real.pi*16)-1)
      + ((r:ℝ)+1)*(9*((24:ℝ)+1)*topTerm 24 64/64*Real.exp (-(Real.pi/2)*64)) ≤ 1/10^15 := by
  obtain ⟨amp,den,tail,_⟩ := exp_bounds h
  have rs : (r:ℝ)+1≤256 := by exact_mod_cast Nat.succ_le_of_lt small
  have a : 4*(((r:ℝ)+1)/2+7)*Real.exp v ≤ 4*(256/2+7)*8 :=
    mul_le_mul (by linarith only [rs]) amp (Real.exp_pos _).le (by norm_num)
  have ratio := div_le_div₀ (by norm_num : 0≤4*((256:ℝ)/2+7)*8) a
    (by norm_num : 0<(2:ℝ)^72-1) (sub_le_sub_right den 1)
  have tp : 0≤9*((24:ℝ)+1)*topTerm 24 64/64 := by unfold topTerm; positivity
  have freq := mul_le_mul rs (mul_le_mul_of_nonneg_left tail tp) (mul_nonneg tp (Real.exp_pos _).le) (by norm_num)
  apply (add_le_add ratio freq).trans
  norm_num [topTerm,Nat.factorial]

set_option exponentiation.threshold 512 in
private theorem site_fixed_error {v : ℝ} (h : v≤8/5) :
    10*Real.exp v/(Real.exp (Real.pi*16)-1)
      + 9*((24:ℝ)+1)*topTerm 24 64/64*Real.exp (-Real.pi*64) ≤ 1/10^18 := by
  obtain ⟨amp,den,_,tail⟩ := exp_bounds h
  have ratio := div_le_div₀ (by norm_num : 0≤(80:ℝ)) (by linarith only [amp] : 10*Real.exp v≤80)
    (by norm_num : 0<(2:ℝ)^72-1) (sub_le_sub_right den 1)
  have tp : 0≤9*((24:ℝ)+1)*topTerm 24 64/64 := by unfold topTerm; positivity
  apply (add_le_add ratio (mul_le_mul_of_nonneg_left tail tp)).trans
  norm_num [topTerm,Nat.factorial]

/-- Absolute error for each of the first 256 updated moments, with the
printed mesh and the actual characteristic function at its last mode. -/
theorem printed_moment_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (r : ℕ) (small : r<256)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (field : (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))≤8/5) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    |moment (update k hk α x) (r+1)-(1/2+finiteMesh (dampedMomentCell ρ w r 24) 16 1024)|
      ≤ 4*damping ρ w 24 0/2^12+1/10^15 := by
  dsimp only
  have err := finite_moment_error k hk α x r 24 1024 (D:=16) (by norm_num) hw (by norm_num) (by norm_num) (by norm_num)
  have tail := moment_fixed_error r small field
  have sq : (Real.sqrt (1/2:ℝ))^24=(1/2:ℝ)^12 := by
    rw [show 24=2*12 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
  dsimp only at err
  norm_num only [Nat.cast_ofNat,show (1024:ℝ)/16=64 by norm_num,sq] at err
  linarith only [err,tail]

theorem printed_site_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (field : (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))≤8/5) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    |(∫ a,siteCost a.1 a.2 ∂(fields k hk α x:Measure Pair))-finiteSite ρ w 24 1024 16|
      ≤ damping ρ w 24 0/(2^24*25)+1/10^18 := by
  dsimp only
  have err := finite_site_error k hk α x 24 1024 (D:=16) (by norm_num) hw (by norm_num) (by norm_num) (by norm_num)
  have tail := site_fixed_error field
  dsimp only at err
  norm_num only [Nat.cast_ofNat,show (1024:ℝ)/16=64 by norm_num] at err
  linarith only [err,tail]

end SurveyPropagation.Fourier
