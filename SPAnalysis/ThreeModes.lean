module
public import SPAnalysis.ModeEnergy
import all SPAnalysis.ModeEnergy
public import SPAnalysis.LowSpectralMoments
import all SPAnalysis.LowSpectralMoments
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace SurveyPropagation.Fourier

def triad (x y v : ℝ) : ModeSpace := x • coordVector 0+y • coordVector 1+v • coordVector 2

private theorem triad_rep (x y v : ℝ) (n : ℕ) : ∀ᵐ t : ℝ,
    triad x y v (n,t) = Real.sqrt (density n t)*(x*(coefficient (node n t) 1).re+
      y*(coefficient (node n t) 2).re+v*(coefficient (node n t) 3).re) := by
  apply on_mode (p := fun ω => triad x y v ω=Real.sqrt (density ω.1 ω.2)*
    (x*(coefficient (node ω.1 ω.2) 1).re+y*(coefficient (node ω.1 ω.2) 2).re+v*(coefficient (node ω.1 ω.2) 3).re))
  filter_upwards [Lp.coeFn_add (x • coordVector 0+y • coordVector 1) (v • coordVector 2),
    Lp.coeFn_add (x • coordVector 0) (y • coordVector 1), Lp.coeFn_smul x (coordVector 0),
    Lp.coeFn_smul y (coordVector 1),Lp.coeFn_smul v (coordVector 2),
    coordVector_rep 0,coordVector_rep 1,coordVector_rep 2] with ω h1 h2 hx hy hv e1 e2 e3
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 hx hy hv
  unfold triad; rw [h1,h2,hx,hy,hv,e1,e2,e3]; ring

private theorem modes_zero (t : ℝ) : (coefficient (node 0 t) 1).re=0 ∧
    (coefficient (node 0 t) 2).re= -(t^2)/2 ∧ (coefficient (node 0 t) 3).re= -(t^2)/2 := by
  norm_num [coefficient,node,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im] <;> constructor <;> ring

private theorem modes_one (t : ℝ) : (coefficient (node 1 t) 1).re= -(1/2) ∧
    (coefficient (node 1 t) 2).re= -(t^2+1/4)/2 ∧ (coefficient (node 1 t) 3).re= -(t^2+1/4)/4 := by
  norm_num [coefficient,node,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im] <;> constructor <;> ring

theorem triad_mode_zero (x y v : ℝ) : modeEnergy (triad x y v) 0=(y+v)^2/8 := by
  have eqn : (fun t : ℝ => (triad x y v (0,t))^2) =ᵐ[volume] fun t => ((y+v)^2/4)*(t^4*density 0 t) := by
    filter_upwards [triad_rep x y v 0] with t ht
    rw [ht,mul_pow,Real.sq_sqrt (density_nonneg ..),(modes_zero t).1,(modes_zero t).2.1,(modes_zero t).2.2]
    ring
  unfold modeEnergy
  rw [integral_congr_ae eqn,integral_const_mul,mode_zero_fourth]
  ring

private theorem quad_weight :
    Integrable (fun t : ℝ => (t^2+1/4)^2*density 1 t) ∧
    (∫ t : ℝ, (t^2+1/4)^2*density 1 t)=1 := by
  have eqn (t : ℝ) : (t^2+1/4)^2*density 1 t=t^4*density 1 t+(1/2)*(t^2*density 1 t)+(1/16)*density 1 t := by ring
  have i0 : Integrable (density 1) := by simpa using moment_density_integrable 1 0 (by decide)
  have i2 := (moment_density_integrable 1 2 (by decide)).const_mul (1/2:ℝ)
  have i4 := moment_density_integrable 1 4 (by decide)
  simp_rw [eqn]
  refine ⟨(i4.add i2).add (i0.const_mul _),?_⟩
  have i42 : Integrable (fun t : ℝ => t^4*density 1 t+(1/2)*(t^2*density 1 t)) := i4.add i2
  rw [integral_add i42 (i0.const_mul (1/16:ℝ)),integral_add i4 i2,integral_const_mul,integral_const_mul,
    mode_one_moments.1,mode_one_moments.2.1,mode_one_moments.2.2]; norm_num

theorem triad_mode_one (x y v : ℝ) : modeEnergy (triad x y v) 1 ≤ x^2+(y+v/2)^2/2 := by
  let z := y+v/2
  have bound : ∀ᵐ t : ℝ, (triad x y v (1,t))^2 ≤
      (x^2/2)*density 1 t+(z^2/2)*((t^2+1/4)^2*density 1 t) := by
    filter_upwards [triad_rep x y v 1] with t ht
    rw [ht,mul_pow,Real.sq_sqrt (density_nonneg ..),(modes_one t).1,(modes_one t).2.1,(modes_one t).2.2]
    have ineq : (x*(-(1/2))+y*(-(t^2+1/4)/2)+v*(-(t^2+1/4)/4))^2 ≤
        x^2/2+(z^2/2)*(t^2+1/4)^2 := by dsimp [z]; nlinarith only [sq_nonneg (x-(y+v/2)*(t^2+1/4))]
    exact (mul_le_mul_of_nonneg_left ineq (density_nonneg 1 t)).trans_eq (by ring)
  have i0 : Integrable (density 1) := by simpa using moment_density_integrable 1 0 (by decide)
  have a := i0.const_mul (x^2/2)
  have b := quad_weight.1.const_mul (z^2/2)
  have hi := integral_mono_ae (square_int_mode (triad x y v) 1) (a.add b) bound
  simp only [Pi.add_apply] at hi
  rw [integral_add a b,integral_const_mul,integral_const_mul,mode_one_moments.1,quad_weight.2] at hi
  change _ ≤ x^2+z^2/2
  exact hi.trans_eq (by ring)

end SurveyPropagation.Fourier
