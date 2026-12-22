module
public import ThreeSat.Tree.Mixture
import all ThreeSat.Tree.Mixture
@[expose] public section


/-! A class of test functions stable under multiplication of the argument
by a real number in [0,1]. It includes every integer moment of an updated
message with the second input held fixed. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Quadrature

open ThreeSat.Tree


open Metric
noncomputable section

def disc := closedBall (1:ℂ) 1

structure Test (f : ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  ext : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F disc ∧
    (∀ z ∈ disc, ‖F z‖ ≤ M) ∧ (∀ x ∈ Icc (0:ℝ) 1, F x = f x)

theorem disc_real {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : (u:ℂ) ∈ disc := by
  rw [disc,mem_closedBall,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.2)]
  linarith only [h.1]

theorem disc_mul {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) {z : ℂ} (hz : z ∈ disc) :
    (u:ℂ)*z ∈ disc := by
  rw [disc,mem_closedBall,dist_eq_norm] at hz ⊢
  rw [show (u:ℂ)*z-1 = (u:ℂ)*(z-1)+((u:ℂ)-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h.1,abs_of_nonpos (sub_nonpos.mpr h.2),Complex.ofReal_one]
  linarith only [mul_le_of_le_one_right h.1 hz]

variable {f : ℝ → ℝ} {M : ℝ}

theorem Test.bound (h : Test f M) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : |f u| ≤ M := by
  obtain ⟨F,_,hb,he⟩ := h.ext
  have hh := hb u (disc_real hu)
  rwa [he u hu,Complex.norm_real,Real.norm_eq_abs] at hh

theorem Test.scale (h : Test f M) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Test (fun x => f (u*x)) M := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  refine ⟨h.pos,F ∘ (fun z => (u:ℂ)*z),hd.comp (by fun_prop) (fun _ hz => disc_mul hu hz),
    fun _ hz => hb _ (disc_mul hu hz),fun x hx => ?_⟩
  rw [Function.comp_apply,← Complex.ofReal_mul]
  exact he _ ⟨mul_nonneg hu.1 hx.1,mul_le_one₀ hu.2 hx.1 hx.2⟩

theorem Test.meas (h : Test f M) : Measurable (fun x : Ioc (0:ℝ) 1 => f x.val) := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  have hc : Continuous (fun x : Ioc (0:ℝ) 1 => F x.val) :=
    hd.continuousOn.comp_continuous (by fun_prop) (fun x => disc_real (Ioc_subset_Icc_self x.2))
  simpa only [Function.comp_def,fun x : Ioc (0:ℝ) 1 => he _ (Ioc_subset_Icc_self x.2),
    Complex.ofReal_re] using Complex.measurable_re.comp hc.measurable

open Complex in
theorem coefficient_bound {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (closedBall 0 1))
    (hb : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ M) (n : ℕ) :
    ‖(cauchyPowerSeries F 0 1).coeff n‖ ≤ M := by
  have hc (t : ℝ) : circleMap (0:ℂ) 1 t ∈ closedBall 0 1 := by simp
  have hh := (hd.continuousOn.comp_continuous (continuous_circleMap _ _) hc).norm
  have hi := intervalIntegral.integral_mono (μ := volume) Real.two_pi_pos.le
    (hh.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun t => hb _ (hc t))
  have hk := norm_cauchyPowerSeries_le F 0 1 n
  rw [FormalMultilinearSeries.norm_apply_eq_norm_coef,abs_one,inv_one,one_pow,mul_one] at hk
  apply hk.trans
  rw [inv_mul_le_iff₀ Real.two_pi_pos]
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using! hi

theorem power_expansion {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (closedBall 0 1))
    (hb : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ M) :
    ∃ c : ℕ → ℝ, (∀ n, |c n| ≤ M) ∧
      ∀ x : ℝ, |x| < 1 → HasSum (fun n => c n * x^n) (F x).re := by
  let P := cauchyPowerSeries F 0 1
  have hp : HasFPowerSeriesOnBall F P 0 1 := hd.hasFPowerSeriesOnBall (R:=1) (by norm_num)
  refine ⟨fun n => (P.coeff n).re,fun n =>
    (Complex.abs_re_le_norm _).trans (coefficient_bound hd hb n),fun x hx => ?_⟩
  have he : (x:ℂ) ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball,edist_zero_right]
    change ‖(x:ℂ)‖ₑ < (↑(1:ℝ≥0):ENNReal)
    rw [enorm_lt_coe]
    change ‖(x:ℂ)‖ < (1:ℝ)
    simpa using hx
  have hs := hp.hasSum he
  simp only [zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at hs
  refine (Complex.reCLM.hasSum hs).congr_fun fun n => ?_
  simp only [Complex.reCLM_apply,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

end
end ThreeSat.Quadrature
