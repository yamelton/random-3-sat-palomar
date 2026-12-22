module
public import SPAnalysis.FieldBounds
import all SPAnalysis.FieldBounds
public import SPAnalysis.FieldModes
import all SPAnalysis.FieldModes
public import SPAnalysis.OperatorBridge
import all SPAnalysis.OperatorBridge
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped NNReal

namespace SurveyPropagation.Fourier

private theorem log_square_int (w : Law) (hw : finiteInverse w) :
    Integrable (fun p : Message => (logCost p)^2) (w : Measure Message) := by
  apply (hw.const_mul 2).mono' (show Measurable (fun p : Message => (logCost p)^2) by unfold logCost; fun_prop).aestronglyMeasurable
  apply ae_of_all
  intro p
  have h0 := logCost_nonneg p
  have h := Real.quadratic_le_exp_of_nonneg h0
  have he : Real.exp (logCost p) = (1-(p:ℝ))⁻¹ := by rw [logCost,Real.exp_neg,Real.exp_log (sub_pos.mpr p.2.2)]
  rw [he] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  linarith

/-- The characteristic function of the actual log-field difference
dominates the Gaussian characteristic function with the same variance. -/
theorem damping_gaussian_lower (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (t : ℝ) :
    Real.exp (-((ρ:ℝ)*∫ p, (logCost p)^2 ∂(w : Measure Message))*t^2) ≤ damping ρ w 0 t := by
  have mi : Integrable (mark (node 0 t)) (w : Measure Message) := by
    apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono'
      (show Measurable (mark (node 0 t)) by unfold mark; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun p => norm_mode_le_one (z := node 0 t) (by norm_num [node])
      (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)
  have eqn (p : Message) : (mark (node 0 t) p).re = Real.cos (t*logCost p) := by
    simp [mark,node,logCost,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  let C := t^2/2
  have sm := log_square_int w hw
  have li : Integrable (fun p : Message => C*(logCost p)^2) (w : Measure Message) := sm.const_mul C
  have lo := integral_mono ((integrable_const (μ := (w : Measure Message)) (1:ℝ)).sub li) mi.re
    (fun p => by change 1-C*(logCost p)^2 ≤ (mark (node 0 t) p).re; rw [eqn]; dsimp [C]
                 linarith only [Real.one_sub_sq_div_two_le_cos (x := t*logCost p)])
  change (∫ p : Message, 1-C*(logCost p)^2 ∂(w : Measure Message)) ≤ _ at lo
  rw [integral_sub (integrable_const (1:ℝ)) li,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,integral_re mi] at lo
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left lo ρ.coe_nonneg
  dsimp [C] at h
  linarith only [h]

private theorem cosh_spread (ab : Factor × Factor) :
    (Real.cosh (fieldDifference ab/2))⁻¹^2 = 1-fieldSpread ab.1 ab.2 := by
  rcases ab with ⟨a,b⟩
  let y := Real.log (a:ℝ)-Real.log (b:ℝ)
  have c : Real.cosh y = ((a:ℝ)/b+(b:ℝ)/a)/2 := by
    rw [Real.cosh_eq,show Real.exp y = (a:ℝ)/b by dsimp [y]; rw [Real.exp_sub,Real.exp_log a.2.1,Real.exp_log b.2.1],
      show Real.exp (-y) = (b:ℝ)/a by dsimp [y]; rw [neg_sub,Real.exp_sub,Real.exp_log b.2.1,Real.exp_log a.2.1]]
  have dbl : Real.cosh y = 2*Real.cosh (y/2)^2-1 := by
    conv_lhs => rw [show y=y/2+y/2 by ring,Real.cosh_add]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (y/2)]
  change (Real.cosh (y/2))⁻¹^2 = 1-(((a:ℝ)-b)/(a+b))^2
  rw [inv_pow]
  have cs : Real.cosh (y/2)^2 = (((a:ℝ)+b)^2)/(4*(a:ℝ)*b) := by
    field_simp [a.2.1.ne',b.2.1.ne'] at c ⊢
    nlinarith only [c, congrArg (fun z : ℝ => (a:ℝ)*b*z) dbl]
  rw [cs]
  field_simp [a.2.1.ne',b.2.1.ne',(add_pos a.2.1 b.2.1).ne']
  ring

/-- Exact Fourier representation of the spread used for the common
class, before any Gaussian approximation. -/
theorem expected_fieldSpread (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) :
    let μ := (fields k hk α x : Measure (Factor × Factor))
    1-(∫ ab, fieldSpread ab.1 ab.2 ∂μ) =
      2*∫ t : ℝ, density 2 t*damping (countRate k α) (productLaw (k-1) (by omega) x) 0 t := by
  let μ := (fields k hk α x : Measure (Factor × Factor))
  have eqn := expected_kernel k hk α x 1 0
  have f (ab : Factor × Factor) :
      (fieldAmplitude ab.1 ab.2)^0*(4*(2*Real.cosh (fieldDifference ab/2))⁻¹^(1+1)/((1:ℝ)+1))
        = (1-fieldSpread ab.1 ab.2)/2 := by
    rw [←cosh_spread]
    norm_num [mul_inv_rev,mul_pow]
    ring
  have v : (∫ t : ℝ, density 2 t*damping (countRate k α) (productLaw (k-1) (by omega) x) 0 t) =
      ∫ ab, (1-fieldSpread ab.1 ab.2)/2 ∂μ :=
    eqn.trans (integral_congr_ae (ae_of_all _ (fun ab => by simpa only [Nat.cast_one] using f ab)))
  rw [integral_div,integral_sub (integrable_const (1:ℝ)) (integrable_fieldSpread (fields k hk α x)),
    integral_const,measureReal_univ_eq_one,one_smul] at v
  dsimp only
  linarith only [v]

end SurveyPropagation.Fourier

