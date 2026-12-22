module
public import SPAnalysis.SharpMean
import all SPAnalysis.SharpMean
public import SPAnalysis.Global
import all SPAnalysis.Global
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace SurveyPropagation.Fourier

/-- The real powers of the warning attenuation have polynomial majorants
on the whole message interval. -/
private theorem sqrt_bounds (r : Message) :
    let y := Real.sqrt (1-(r:ℝ))
    y ≤ 1-(r:ℝ)/2-(r:ℝ)^2/8 ∧ y^3 ≤ 1-3*(r:ℝ)/2+(r:ℝ)^2/2 := by
  let y := Real.sqrt (1-(r:ℝ))
  have pos : 0 ≤ y := Real.sqrt_nonneg _
  have up : y ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith only [r.2.1])
  have eqn : y^2=1-(r:ℝ) := Real.sq_sqrt (sub_pos.mpr r.2.2).le
  have replace : (r:ℝ)=1-y^2 := by linarith only [eqn]
  change y ≤ _ ∧ y^3 ≤ _
  rw [replace]
  constructor
  · nlinarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr up) 3) (show 0 ≤ 3+y by linarith only [pos])]
  · nlinarith only [mul_nonneg (sq_nonneg y) (sq_nonneg (1-y))]

theorem damping_three_warning (ρ : ℝ≥0) (w : Law) :
    let m := moment w 1
    let s := moment w 2
    damping ρ w 1 0 ≤ Real.exp (-(ρ:ℝ)*(m+s/4)) ∧
    damping ρ w 2 0 = Real.exp (-2*(ρ:ℝ)*m) ∧
    damping ρ w 3 0 ≤ Real.exp ((ρ:ℝ)*(-3*m+s)) := by
  let μ := (w : Measure Message)
  let R (r : Message) := (r:ℝ)
  let Y (r : Message) := Real.sqrt (1-(r:ℝ))
  have i₁ : Integrable R μ := by simpa [R,μ] using integrable_monomial w 1
  have i₂ : Integrable (fun r => R r^2) μ := integrable_monomial w 2
  have av : (∫ r, R r ∂μ)=moment w 1 := by simp only [R,μ,moment,pow_one]
  have av₂ : (∫ r, R r^2 ∂μ)=moment w 2 := rfl
  have iy (n : ℕ) : Integrable (fun r => Y r^n) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (show Measurable (fun r => Y r^n) by dsimp [Y]; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) n)]
      exact pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_left (by norm_num)).2 (by nlinarith only [r.2.1]))
  have first : (∫ r, Y r^1 ∂μ) ≤ 1-moment w 1/2-moment w 2/8 := by
    have i : Integrable (fun r => 1-R r/2) μ := (integrable_const (1:ℝ)).sub (i₁.div_const 2)
    have j : Integrable (fun r => R r^2/8) μ := i₂.div_const 8
    have le := integral_mono (iy 1) (i.sub j) (fun r => by simpa only [pow_one] using (sqrt_bounds r).1)
    change _ ≤ ∫ r, 1-R r/2-R r^2/8 ∂μ at le
    rw [integral_sub i j,integral_sub (integrable_const (1:ℝ)) (i₁.div_const 2),
      integral_div,integral_div,av,av₂,integral_const,measureReal_univ_eq_one,one_smul] at le
    exact le
  have second : (∫ r, Y r^2 ∂μ)=1-moment w 1 := by
    have yy (r : Message) : Y r^2 = 1-R r := Real.sq_sqrt (sub_pos.mpr r.2.2).le
    simp_rw [yy]
    rw [integral_sub (integrable_const (1:ℝ)) i₁,av,integral_const,measureReal_univ_eq_one,one_smul]
  have third : (∫ r, Y r^3 ∂μ) ≤ 1-3*moment w 1/2+moment w 2/2 := by
    have i : Integrable (fun r => 1-3*R r/2) μ := (integrable_const (1:ℝ)).sub ((i₁.const_mul 3).div_const 2)
    have j : Integrable (fun r => R r^2/2) μ := i₂.div_const 2
    have le := integral_mono (iy 3) (i.add j) (fun r => (sqrt_bounds r).2)
    change _ ≤ ∫ r, 1-3*R r/2+R r^2/2 ∂μ at le
    rw [integral_add i j,integral_sub (integrable_const (1:ℝ)) ((i₁.const_mul 3).div_const 2),
      integral_div,integral_div,integral_const_mul,av,av₂,integral_const,measureReal_univ_eq_one,one_smul] at le
    exact le
  dsimp only
  simp only [damping_at_zero]
  change Real.exp (2*(ρ:ℝ)*((∫ r, Y r^1 ∂μ)-1)) ≤ _ ∧ Real.exp (2*(ρ:ℝ)*((∫ r, Y r^2 ∂μ)-1))=_ ∧ Real.exp (2*(ρ:ℝ)*((∫ r, Y r^3 ∂μ)-1))≤_
  refine ⟨Real.exp_le_exp.mpr ?_,?_,Real.exp_le_exp.mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left first ρ.coe_nonneg]
  · rw [second]; congr 1; ring
  · linarith only [mul_le_mul_of_nonneg_left third ρ.coe_nonneg]

private theorem square_lower (x : Law) : moment x 1-1/4 ≤ moment x 2 := by
  have i : Integrable (fun r : Message => (r:ℝ)) (x : Measure Message) := by simpa using integrable_monomial x 1
  have e := integral_mono (i.sub (integrable_const (1/4:ℝ))) (integrable_monomial x 2)
    (fun r => by change (r:ℝ)-1/4 ≤ (r:ℝ)^2; nlinarith only [sq_nonneg ((r:ℝ)-1/2)])
  change (∫ r : Message, (r:ℝ)-1/4 ∂(x : Measure Message)) ≤ _ at e
  rw [integral_sub i (integrable_const (1/4:ℝ)),integral_const,measureReal_univ_eq_one,one_smul] at e
  simpa only [moment,pow_one] using e

/-- The fourth moment of the mean lower bound and the fourth power of
the second-moment bounds control all three modes needed for five-SAT. -/
theorem five_output_mean {t : ℝ} (ht : t ∈ domain 5) {x : Law} (hx : Common.inClass 5 x) :
    (1-Common.p 5)/2 ≤ moment (update 5 (by decide) t.toNNReal x) 1 := by
  let ρ := countRate 5 t.toNNReal
  let w := productLaw 4 (by decide) x
  let m := moment w 1
  let s := moment w 2
  have den : 32*Real.log 2-2 ≤ t ∧ t ≤ 32*Real.log 2 := by
    norm_num [domain,leftDensity,rightDensity] at ht ⊢; exact ht
  have pos := (density_pos 5 (by decide) t ht).le
  have rate : (ρ:ℝ) = 5*t/2 := by simp [ρ,countRate,max_eq_left pos]
  have low : 5*(32*Real.log 2-2)/2 ≤ (ρ:ℝ) := by rw [rate]; linarith only [den.1]
  have up : (ρ:ℝ) ≤ 5*(32*Real.log 2)/2 := by rw [rate]; linarith only [den.2]
  have m1 : (31/64:ℝ) ≤ moment x 1 := (show 31/64 ≤ (1-Common.p 5)/2 by norm_num [Common.p]).trans hx.1
  have m2 : (15/64:ℝ) ≤ moment x 2 := by linarith only [m1,square_lower x]
  have u2 : moment x 2 ≤ 761/2560 := by
    exact (hx.2.1 2 (by decide)).trans (by norm_num [Common.b,Common.epsilon,Common.p])
  have ml : (31/64:ℝ)^4 ≤ m := (pow_le_pow_left₀ (by norm_num) m1 4).trans_eq (productLaw_moment _ _ _ _).symm
  have sl : (15/64:ℝ)^4 ≤ s := (pow_le_pow_left₀ (by norm_num) m2 4).trans_eq (productLaw_moment _ _ _ _).symm
  have su : s ≤ (761/2560:ℝ)^4 := (productLaw_moment 4 (by decide) x 2).le.trans (pow_le_pow_left₀ (moment_nonneg _ _) u2 4)
  have L : 0 ≤ 5*(32*Real.log 2-2)/2 := by linarith only [Real.log_two_gt_d9]
  have em := mul_le_mul low ml (by positivity) ρ.coe_nonneg
  have es := mul_le_mul low sl (by positivity) ρ.coe_nonneg
  have eu := mul_le_mul up su (moment_nonneg w 2) (by linarith only [Real.log_two_gt_d9])
  have c1 : 4*Real.log 2+1/25 ≤ (ρ:ℝ)*(m+s/4) := by
    linarith only [em,es,Real.log_two_gt_d9,Real.log_two_lt_d9]
  have c2 : 8*Real.log 2 ≤ 2*(ρ:ℝ)*m := by
    linarith only [em,Real.log_two_gt_d9,Real.log_two_lt_d9]
  have c3 : 11*Real.log 2 ≤ (ρ:ℝ)*(3*m-s) := by
    linarith only [em,eu,Real.log_two_gt_d9,Real.log_two_lt_d9]
  have negpow (n : ℕ) : Real.exp (-((n:ℝ)*Real.log 2))=((2:ℝ)^n)⁻¹ := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have one := Real.add_one_le_exp (1/25:ℝ)
  have q1 : Real.exp (-(ρ:ℝ)*(m+s/4)) ≤ 25/416 := by
    have e := Real.exp_le_exp.mpr (neg_le_neg c1)
    rw [neg_add,Real.exp_add,show (-(4*Real.log 2))= -((4:ℕ)*Real.log 2) by norm_num,negpow,Real.exp_neg (1/25:ℝ)] at e
    have i := (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (1/25:ℝ)+1)).mpr one
    rw [neg_mul]
    norm_num only [Nat.reducePow] at e
    linarith only [e,i]
  have q2 : Real.exp (-2*(ρ:ℝ)*m) ≤ 1/256 := by
    have e := Real.exp_le_exp.mpr (neg_le_neg c2)
    rw [show -(8*Real.log 2)= -((8:ℕ)*Real.log 2) by norm_num,negpow] at e
    convert e using 1 <;> norm_num <;> ring
  have q3 : Real.exp ((ρ:ℝ)*(-3*m+s)) ≤ 1/2048 := by
    have e := Real.exp_le_exp.mpr (neg_le_neg c3)
    rw [show -(11*Real.log 2)= -((11:ℕ)*Real.log 2) by norm_num,negpow] at e
    convert e using 1 <;> norm_num <;> ring
  obtain ⟨h1,h2,h3⟩ := damping_three_warning ρ w
  have d2 := h2.le.trans q2
  have lower := first_three_mean 5 (by decide) t.toNNReal x
  change 1-damping ρ w 1 0/2-(damping ρ w 2 0+damping ρ w 3 0)/4 ≤ _ at lower
  norm_num [Common.p]
  linarith only [h1.trans q1,d2,h3.trans q3,lower]

end SurveyPropagation.Fourier

