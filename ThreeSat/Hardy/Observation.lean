module
public import ThreeSat.Hardy.Bessel
import all ThreeSat.Hardy.Bessel
@[expose] public section


/-! A bounded analytic test of a warning is stable in the square sum
of its ordinary moments. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Hardy

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section


def Near (μ ν : Measure Msg) (e : ℝ) : Prop :=
  ∀ n : ℕ, ∑ i ∈ range n, (moment μ i-moment ν i)^2 ≤ e^2
def Finite (μ : Measure Msg) := Integrable (fun p : Msg => (1-p.val)⁻¹) μ

variable {F : ℂ → ℂ} {f : ℝ → ℝ} {M e : ℝ} {μ ν : Measure Msg}

theorem expand (hd : DifferentiableOn ℂ F (closedBall 0 1))
    (p : Msg) : HasSum (fun n => coefficient F n * (p.val)^n) (F p.val).re := by
  have hp : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 1) 0 1 :=
    hd.hasFPowerSeriesOnBall (R:=1) (by norm_num)
  have he : (p.val:ℂ) ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball,edist_zero_right]
    change ‖(p.val:ℂ)‖ₑ < (↑(1:ℝ≥0):ENNReal)
    rw [enorm_lt_coe]
    change ‖(p.val:ℂ)‖ < (1:ℝ)
    simpa [abs_of_nonneg p.2.1] using p.2.2
  have hs := hp.hasSum he
  simp only [zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at hs
  refine (Complex.reCLM.hasSum hs).congr_fun fun n => ?_
  simp only [coefficient_eq,Complex.reCLM_apply,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem eval_mean (h : Finite μ) (hd : DifferentiableOn ℂ F (closedBall 0 1))
    (hb : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ M)
    (hf : ∀ p : Msg, (F p.val).re = f p.val) :
    HasSum (fun n => coefficient F n * moment μ n) (∫ p : Msg, f p.val ∂μ) := by
  have he (p : Msg) := (hasSum_geometric_of_lt_one p.2.1 p.2.2).mul_left M
  refine (hasSum_integral_of_dominated_convergence (fun n (p : Msg) => M * p.val^n)
    (F:=fun n (p : Msg) => coefficient F n * p.val^n)
    (f:=fun p : Msg => f p.val)
    (fun n => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (ae_of_all _ fun p => (he p).summable) ?_ ?_).congr_fun ?_
  · intro n
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg p.2.1 n),coefficient_eq]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
        (coefficient_bound hd hb _)) (pow_nonneg p.2.1 _)
  · simp_rw [(he _).tsum_eq]
    exact h.const_mul _
  · exact ae_of_all _ fun p => by dsimp only; rw [← hf p]; exact expand hd p
  intro n
  rw [integral_const_mul]; rfl

theorem Near.apply (h : Near μ ν e) (hμ : Finite μ) (hν : Finite ν) (he : 0 ≤ e)
    (hd : DifferentiableOn ℂ F (closedBall 0 1)) (hM : 0 ≤ M)
    (hb : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ M)
    (hf : ∀ p : Msg, (F p.val).re = f p.val) :
    |(∫ p : Msg, f p.val ∂μ)-(∫ p : Msg, f p.val ∂ν)| ≤ e*M := by
  have hs := (eval_mean hμ hd hb hf).sub (eval_mean hν hd hb hf)
  apply le_of_tendsto hs.tendsto_sum_nat.abs
  apply Eventually.of_forall
  intro n
  have hc : OnCircle F := hd.continuousOn.mono sphere_subset_closedBall
  have hi := bessel_bound hc (fun z hz => hb z (sphere_subset_closedBall hz)) n 0
  simp only [zero_add] at hi
  simp only [← mul_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_comm (e^2)]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hi (h n)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem Near.jump (h : Near μ ν e) (hμ : Finite μ) (hν : Finite ν) (he : 0 ≤ e)
    (hf : Test f M) :
    |(∫ p : Msg, f (1-p.val) ∂μ)-(∫ p : Msg, f (1-p.val) ∂ν)| ≤ e*M := by
  obtain ⟨F,hd,hb,hs⟩ := hf.ext
  have hm : MapsTo (fun z : ℂ => 1-z) (closedBall 0 1) disc := by
    intro z hz
    simpa [disc,mem_closedBall,dist_eq_norm] using hz
  refine h.apply hμ hν he (f:=fun x => f (1-x))
    (hd.comp (by fun_prop) hm) hf.pos (fun z hz => hb _ (hm hz)) ?_
  intro p
  simp only [Function.comp_apply,← Complex.ofReal_one,← Complex.ofReal_sub]
  rw [hs _ ⟨sub_nonneg.mpr p.2.2.le,sub_le_self _ p.2.1⟩,Complex.ofReal_re]

end
end ThreeSat.Hardy
