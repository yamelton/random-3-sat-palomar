module
public import SPAnalysis.SiteRightError
import all SPAnalysis.SiteRightError
public import SPAnalysis.PrintedGridErrors
import all SPAnalysis.PrintedGridErrors
@[expose] public section


noncomputable section
open MeasureTheory
open scoped NNReal
namespace SurveyPropagation.Fourier
set_option exponentiation.threshold 512

theorem refined_moment_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (r : ℕ) (small : r<8192)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (field : (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))≤8/5) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    |moment (update k hk α x) (r+1)-(1/2+finiteMesh (dampedMomentCell ρ w r 32) 16 1024)| ≤
      4*damping ρ w 32 0/2^16+1/10^10 := by
  dsimp only
  have err := finite_moment_error k hk α x r 32 1024 (D:=16) (by norm_num) hw (by norm_num) (by norm_num) (by norm_num)
  let V := (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))
  obtain ⟨amp,den,tail,_⟩ := exp_bounds (show V≤8/5 from field)
  have rs : (r:ℝ)+1≤8192 := by exact_mod_cast Nat.succ_le_of_lt small
  have a : 4*(((r:ℝ)+1)/2+7)*Real.exp V≤4*(8192/2+7)*8 :=
    mul_le_mul (by linarith only [rs]) amp (Real.exp_pos _).le (by norm_num)
  have ratio := div_le_div₀ (by norm_num : 0≤4*((8192:ℝ)/2+7)*8) a
    (by norm_num : 0<(2:ℝ)^72-1) (sub_le_sub_right den 1)
  have tp : 0≤9*((32:ℝ)+1)*topTerm 32 64/64 := by unfold topTerm; positivity
  have freq := mul_le_mul rs (mul_le_mul_of_nonneg_left tail tp) (mul_nonneg tp (Real.exp_pos _).le) (by norm_num)
  have smallErr := add_le_add ratio freq
  have upper : 4*(((r:ℝ)+1)/2+7)*Real.exp V/(Real.exp (Real.pi*16)-1)+
    ((r:ℝ)+1)*(9*((32:ℝ)+1)*topTerm 32 64/64*Real.exp (-(Real.pi/2)*64))≤1/10^10 :=
    smallErr.trans (by norm_num [topTerm,Nat.factorial])
  have sq : (Real.sqrt (1/2:ℝ))^32=(1/2:ℝ)^16 := by
    rw [show 32=2*16 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
  dsimp only at err
  norm_num only [Nat.cast_ofNat,show (1024:ℝ)/16=64 by norm_num,sq] at err
  dsimp only [V] at upper; linarith only [err,upper]

theorem refined_site_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (field : (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))≤8/5) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    |(∫ a,siteCost a.1 a.2 ∂(fields k hk α x:Measure Pair))-finiteSite ρ w 32 1024 16| ≤
      damping ρ w 32 0/(33*2^32)+1/10^18 := by
  dsimp only
  have err := finite_site_error k hk α x 32 1024 (D:=16) (by norm_num) hw (by norm_num) (by norm_num) (by norm_num)
  have bound := right_error_numeric field
  dsimp only at err
  norm_num only [Nat.cast_ofNat,show (1024:ℝ)/16=64 by norm_num] at err
  linarith only [err,bound]

end SurveyPropagation.Fourier
