module
public import CertifiedDecision
public import SPAnalysis.ThreeGridError
import all SPAnalysis.ThreeGridError
public meta import SPAnalysis.ThreeGridError
public import SPAnalysis.PrintedMesh
import all SPAnalysis.PrintedMesh
public meta import SPAnalysis.PrintedMesh
public import SPAnalysis.OrbitExpTable
import all SPAnalysis.OrbitExpTable
public meta import SPAnalysis.OrbitExpTable
public import GlobalAudit.Orbit
import all GlobalAudit.Orbit
public meta import GlobalAudit.Orbit
@[expose] public section


noncomputable section
open MeasureTheory
open scoped NNReal
namespace SurveyPropagation.Fourier
open SPA SPA.ThreeBox
set_option exponentiation.threshold 512

theorem orbit_alias :
    aliasFactor.Contains (1/(Real.exp (Real.pi*8)-1)) := by
  let e := expNeg (neg (scale SPA.pi 8))
  have pass : ok e=true ∧ 0<(sub one e).lo := by unfold e; record_decision
  have val := SPA.I.contains_expNeg (SPA.I.contains_neg (SPA.I.contains_scale SPA.I.contains_pi 8)) pass.1
  have oneI : one.Contains 1 := by simpa [one] using SPA.I.contains_whole 1
  have d := SPA.I.contains_divPos val (SPA.I.contains_sub oneI val) pass.2
  change aliasFactor.Contains _ at d
  convert d using 1
  norm_num only [Nat.cast_ofNat]
  rw [Real.exp_neg]
  have pos : 1<Real.exp (Real.pi*8) := Real.one_lt_exp_iff.mpr (by positivity)
  have P := Real.exp_pos (Real.pi*8)
  field_simp [P.ne', (sub_pos.mpr pos).ne'] <;> ring

/-- The analytic error paid by the actual orbit grid, using its final mode
and its per-moment rounding of the frequency truncation and mesh error. -/
theorem orbit_moment_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : SurveyPropagation.Law) (r : ℕ) (small : r<256)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (field : Real.exp ((countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message)))≤5) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    let err := add (scale aliasFactor (20*(r+1+14))) (rat 1 (10^13))
    |SurveyPropagation.moment (update k hk α x) (r+1)-(1/2+finiteMesh (dampedMomentCell ρ w r 18) 8 512)| ≤
      damping ρ w 18 0/128+err.upper := by
  dsimp only
  let V := (countRate k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(productLaw (k-1) (by omega) x:Measure Message))
  have err := finite_moment_error k hk α x r 18 512 (D:=8) (by norm_num) hw (by norm_num) (by norm_num) (by norm_num)
  have tail := (exp_bounds (v:=0) (by norm_num)).2.2.1
  have rs : (r:ℝ)+1≤256 := by exact_mod_cast Nat.succ_le_of_lt small
  have tp : 0≤9*((18:ℝ)+1)*topTerm 18 64/64 := by unfold topTerm; positivity
  have freq := mul_le_mul rs (mul_le_mul_of_nonneg_left tail tp) (mul_nonneg tp (Real.exp_pos _).le) (by norm_num)
  have fq : ((r:ℝ)+1)*(9*((18:ℝ)+1)*topTerm 18 64/64*Real.exp (-(Real.pi/2)*64))≤1/10^13 :=
    freq.trans (by norm_num [topTerm,Nat.factorial])
  have rhs := (SPA.I.contains_add (SPA.I.contains_scale orbit_alias (20*(r+1+14)))
    (SPA.I.contains_rat 1 (10^13) (by decide))).2
  push_cast at rhs
  have hi : 4*(((r:ℝ)+1)/2+7)*Real.exp V ≤ (20:ℝ)*((r:ℝ)+1+14) := by
    have m := mul_le_mul_of_nonneg_left field (show 0≤4*(((r:ℝ)+1)/2+7) by positivity)
    change _*Real.exp V≤_ at m
    linarith only [m,Nat.cast_nonneg (α:=ℝ) r]
  have den := sub_pos.mpr (Real.one_lt_exp_iff.mpr (show 0<Real.pi*8 by positivity))
  have rat := div_le_div_of_nonneg_right hi den.le
  have both := add_le_add rat fq
  have sq : (Real.sqrt (1/2:ℝ))^18=(1/2:ℝ)^9 := by
    rw [show 18=2*9 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
  dsimp only at err
  norm_num only [Nat.cast_ofNat,show (512:ℝ)/8=64 by norm_num,sq] at err
  dsimp only [V] at both
  apply err.trans
  rw [add_assoc,one_div_mul_eq_div]
  apply add_le_add_right
  apply le_trans _ rhs
  convert both using 1 <;> ring

end SurveyPropagation.Fourier
