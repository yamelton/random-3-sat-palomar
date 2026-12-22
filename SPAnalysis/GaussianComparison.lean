module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SurveyPropagation.Gaussian

private theorem quad_integrable (s : ℝ≥0) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a*x^2+b*x)) (gaussianReal 0 s) := by
  apply (integrable_const (μ := gaussianReal 0 s) (Real.exp (b^2/(4*a)))).mono'
    (show Measurable (fun x : ℝ => Real.exp (-a*x^2+b*x)) by fun_prop).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
  nlinarith only [sq_nonneg (2*a*x-b)]

/-- Completing the square gives a Gaussian Laplace transform with an
additional linear term. Here s is the variance. -/
theorem quadratic_mgf (s : ℝ≥0) (hs : 0 < s) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Real.exp (-a*x^2+b*x) ∂gaussianReal 0 s) =
    (Real.sqrt (1+2*a*(s:ℝ)))⁻¹ * Real.exp (b^2*(s:ℝ)/(2*(1+2*a*(s:ℝ)))) := by
  let d := 1+2*a*(s:ℝ)
  have sp : 0 < (s:ℝ) := hs
  have dp : 0 < d := by dsimp [d]; positivity
  let u : ℝ≥0 := ⟨(s:ℝ)/d,(div_pos sp dp).le⟩
  have up : 0 < u := div_pos sp dp
  have cv : (u:ℝ)=(s:ℝ)/d := rfl
  have norm : (Real.sqrt (2*Real.pi*(s:ℝ)))⁻¹ =
      (Real.sqrt d)⁻¹*(Real.sqrt (2*Real.pi*(u:ℝ)))⁻¹ := by
    rw [←mul_inv_rev,←Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi*(u:ℝ))]
    congr 2
    rw [cv]
    field_simp
  have expon (x : ℝ) : -x^2/(2*(s:ℝ))+(-a*x^2+b*x) = -x^2/(2*(u:ℝ))+b*x := by
    rw [cv]
    dsimp [d] at dp ⊢
    field_simp [sp.ne',dp.ne']
    ring
  have eqn (x : ℝ) :
      gaussianPDFReal 0 s x * Real.exp (-a*x^2+b*x) =
      (Real.sqrt d)⁻¹ * (gaussianPDFReal 0 u x * Real.exp (b*x)) := by
    simp only [gaussianPDFReal,sub_zero]
    rw [norm]
    calc _ = (Real.sqrt d)⁻¹*(Real.sqrt (2*Real.pi*(u:ℝ)))⁻¹*
        Real.exp (-x^2/(2*(s:ℝ))+(-a*x^2+b*x)) := by rw [Real.exp_add (-x^2/(2*(s:ℝ))) (-a*x^2+b*x)]; ring
       _ = _ := by rw [expon,Real.exp_add (-x^2/(2*(u:ℝ))) (b*x)]; ring
  rw [integral_gaussianReal_eq_integral_smul hs.ne']
  simp only [smul_eq_mul,eqn,integral_const_mul]
  have ident : (∫ x : ℝ, gaussianPDFReal 0 u x*Real.exp (b*x)) =
      (∫ x : ℝ, Real.exp (b*x) ∂gaussianReal 0 u) := by
    rw [integral_gaussianReal_eq_integral_smul up.ne']; rfl
  rw [ident]
  have mg := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := u)) b
  change (∫ x : ℝ, Real.exp (b*x) ∂gaussianReal 0 u) = _ at mg
  rw [mg,zero_mul,zero_add,cv]
  congr 2
  change (s:ℝ)/d*b^2/2 = b^2*s/(2*d)
  field_simp [dp.ne']

private def sech2 (x : ℝ) := (Real.cosh x)⁻¹^2

private theorem sech2_int (s : ℝ≥0) : Integrable sech2 (gaussianReal 0 s) := by
  apply (integrable_const (μ := gaussianReal 0 s) (1:ℝ)).mono'
    (show Measurable sech2 by unfold sech2; fun_prop).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos x).le) (inv_le_one_of_one_le₀ (Real.one_le_cosh x))

/-- A pointwise square gives the Gaussian lower estimate for the
hyperbolic secant. c is any real constant. -/
theorem sech2_lower (s : ℝ≥0) (hs : 0 < s) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    let U := (Real.sqrt (1+2*a*(s:ℝ)))⁻¹
    let D := (Real.sqrt (1+4*a*(s:ℝ)))⁻¹
    2*c*U - c^2/2*D*(1+Real.exp (2*(s:ℝ)/(1+4*a*(s:ℝ)))) ≤
      ∫ x : ℝ, (Real.cosh x)⁻¹^2 ∂gaussianReal 0 s := by
  let q (A B x : ℝ) := Real.exp (-A*x^2+B*x)
  have ia := quad_integrable s ha (0:ℝ)
  have ip := quad_integrable s (show 0 < 2*a by positivity) (2:ℝ)
  have iz := quad_integrable s (show 0 < 2*a by positivity) (0:ℝ)
  have im := quad_integrable s (show 0 < 2*a by positivity) (-2:ℝ)
  have lhs : Integrable (fun x => 2*c*q a 0 x-c^2/4*(q (2*a) 2 x+2*q (2*a) 0 x+q (2*a) (-2) x))
      (gaussianReal 0 s) := (ia.const_mul _).sub (((ip.add (iz.const_mul _)).add im).const_mul _)
  have pt (x : ℝ) : 2*c*q a 0 x-c^2/4*(q (2*a) 2 x+2*q (2*a) 0 x+q (2*a) (-2) x) ≤ sech2 x := by
    let w := Real.exp (-a*x^2)
    have id (b : ℝ) : q (2*a) b x = w^2*Real.exp (b*x) := by
      dsimp [q,w]
      rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; push_cast; ring
    have ec : Real.exp (2*x)+2+Real.exp (-2*x) = 4*(Real.cosh x)^2 := by
      rw [Real.cosh_eq,show 2*x=x+x by ring,show -2*x=(-x)+(-x) by ring,Real.exp_add,Real.exp_add]
      have ee : Real.exp x*Real.exp (-x)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      nlinarith only [ee]
    have n := sq_nonneg ((Real.cosh x)⁻¹-c*w*Real.cosh x)
    have cancel := mul_inv_cancel₀ (Real.cosh_pos x).ne'
    simp only [id,zero_mul,Real.exp_zero,mul_one] 
    change 2*c*Real.exp (-a*x^2+0*x)-_ ≤ (Real.cosh x)⁻¹^2
    simp only [zero_mul,add_zero]
    change 2*c*w-_ ≤ _
    nlinarith only [n,congrArg (fun z : ℝ => c^2/4*w^2*z) ec,congrArg (fun z : ℝ => 2*c*w*z) cancel]
  have cmp := integral_mono lhs (sech2_int s) pt
  change (∫ x : ℝ, 2*c*q a 0 x-c^2/4*(q (2*a) 2 x+2*q (2*a) 0 x+q (2*a) (-2) x) ∂gaussianReal 0 s) ≤ _ at cmp
  have i₁ : Integrable (fun x => 2*c*q a 0 x) (gaussianReal 0 s) := ia.const_mul _
  have i₂ : Integrable (fun x => 2*q (2*a) 0 x) (gaussianReal 0 s) := iz.const_mul _
  have i₃ : Integrable (fun x => q (2*a) 2 x+2*q (2*a) 0 x) (gaussianReal 0 s) := ip.add i₂
  have i₄ : Integrable (fun x => c^2/4*(q (2*a) 2 x+2*q (2*a) 0 x+q (2*a) (-2) x)) (gaussianReal 0 s) :=
    (i₃.add im).const_mul _
  rw [integral_sub i₁ i₄,
    integral_const_mul,integral_const_mul,
    integral_add (f := fun x => q (2*a) 2 x+2*q (2*a) 0 x) (g := q (2*a) (-2)) i₃ im,
    integral_add (f := q (2*a) 2) (g := fun x => 2*q (2*a) 0 x) ip i₂,integral_const_mul] at cmp
  dsimp only [q] at cmp
  rw [quadratic_mgf s hs ha,quadratic_mgf s hs (by positivity : 0 < 2*a) 2,
    quadratic_mgf s hs (by positivity : 0 < 2*a) 0,quadratic_mgf s hs (by positivity : 0 < 2*a) (-2)] at cmp
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,Real.exp_zero,mul_one] at cmp
  have iden : 2*(2*a)=4*a := by ring
  rw [iden] at cmp
  have den : 0 < 1+4*a*(s:ℝ) := by positivity
  have e : (2:ℝ)^2*s/(2*(1+4*a*s))=2*s/(1+4*a*s) := by field_simp [den.ne'] <;> ring
  have e' : (-2:ℝ)^2*s/(2*(1+4*a*s))=2*s/(1+4*a*s) := by field_simp [den.ne'] <;> ring
  rw [e,e'] at cmp
  dsimp only
  dsimp only [sech2] at cmp
  linarith only [cmp]

end SurveyPropagation.Gaussian

