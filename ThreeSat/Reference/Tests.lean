module
public import ThreeSat.Reference.Distribution
import all ThreeSat.Reference.Distribution
@[expose] public section


/-! The two non-polynomial tests for independent fields. After fixing
either coordinate, every moment of the message has bound one. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


noncomputable section

open ThreeSat.Stability

def H (b : ℝ) (z : ℂ) : ℂ := b+(1-(b:ℂ))*z
def cost (a b : ℝ) := -log (Stability.norm a b)
def control (a : ℝ) := 5-log a

variable {b : ℝ} {z : ℂ}

theorem re_disc (hz : z ∈ disc) : 0 ≤ z.re := by
  rw [disc,Metric.mem_closedBall,dist_eq_norm] at hz
  have hh := (Complex.abs_re_le_norm _).trans hz
  rw [Complex.sub_re,Complex.one_re] at hh
  linarith [(abs_le.mp hh).1]

theorem H_re (hb : b ∈ Ioc (0:ℝ) 1) (hz : z ∈ disc) : b ≤ (H b z).re := by
  simp only [H,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.sub_re,Complex.one_re,
    Complex.ofReal_im,Complex.sub_im,Complex.one_im,sub_zero,zero_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hb.2) (re_disc hz))

theorem H_pos (hb : b ∈ Ioc (0:ℝ) 1) (hz : z ∈ disc) : 0 < (H b z).re :=
  hb.1.trans_le (H_re hb hz)

theorem H_ne (hb : b ∈ Ioc (0:ℝ) 1) (hz : z ∈ disc) : H b z ≠ 0 :=
  fun he => (H_pos hb hz).ne' (by rw [he]; rfl)

theorem H_left (a b : ℝ) : H b a = (Stability.norm a b:ℂ) := by
  unfold H Stability.norm
  push_cast
  ring

theorem H_bound (hb : b ∈ Ioc (0:ℝ) 1) (hz : z ∈ disc) : ‖H b z‖ ≤ 2 := by
  rw [disc,Metric.mem_closedBall,dist_eq_norm] at hz
  rw [show H b z = 1+((1-b:ℝ):ℂ)*(z-1) by unfold H; push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hb.2) hz,hb.1]

theorem less_H (hb : b ∈ Ioc (0:ℝ) 1) (hz : z ∈ disc) :
    ‖z*(1-(b:ℂ))‖ ≤ ‖H b z‖ := by
  let a := z*(1-(b:ℂ))
  have he : H b z = b+a := by unfold H a; ring
  have ha : 0 ≤ a.re := by
    simp [a,Complex.mul_re]
    exact mul_nonneg (re_disc hz) (sub_nonneg.mpr hb.2)
  change ‖a‖ ≤ ‖H b z‖
  rw [he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_add]
  nlinarith only [mul_nonneg hb.1.le ha,sq_nonneg b]

theorem less_H' (hb : b ∈ Ioc (0:ℝ) 1) (hz : z ∈ disc) :
    ‖(b:ℂ)*(1-z)‖ ≤ ‖H b z‖ := by
  have hu := (H_re hb hz).trans (Complex.re_le_norm _)
  rw [disc,Metric.mem_closedBall,dist_comm,dist_eq_norm] at hz
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.1]
  exact (mul_le_of_le_one_right hb.1.le hz).trans hu

theorem power_left (hb : b ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    Test (fun a => root a b ^ n) 1 := by
  refine ⟨zero_le_one,(fun z => (z*(1-(b:ℂ))/H b z)^n), ?_, fun z hz => ?_,fun a _ => ?_⟩
  · exact DifferentiableOn.pow ((show DifferentiableOn ℂ (fun z : ℂ => z*(1-(b:ℂ))) disc
      by fun_prop).div (show DifferentiableOn ℂ (H b) disc by unfold H; fun_prop)
      (fun _ hz => H_ne hb hz)) n
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr (H_ne hb hz))).mpr (less_H hb hz))
  dsimp only
  rw [H_left,root]
  push_cast
  rfl

theorem power_right (hb : b ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    Test (fun a => root b a ^ n) 1 := by
  refine ⟨zero_le_one,(fun z => ((b:ℂ)*(1-z)/H b z)^n), ?_, fun z hz => ?_,fun a _ => ?_⟩
  · exact DifferentiableOn.pow ((show DifferentiableOn ℂ (fun z : ℂ => (b:ℂ)*(1-z)) disc
      by fun_prop).div (show DifferentiableOn ℂ (H b) disc by unfold H; fun_prop)
      (fun _ hz => H_ne hb hz)) n
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr (H_ne hb hz))).mpr (less_H' hb hz))
  dsimp only
  rw [H_left,root,show Stability.norm b a = Stability.norm a b by unfold Stability.norm; ring]
  push_cast
  rfl

theorem control_pos (hb : b ∈ Ioc (0:ℝ) 1) : 0 < control b :=
  sub_pos.mpr ((log_nonpos hb.1.le hb.2).trans_lt (by norm_num))

theorem log_left (hb : b ∈ Ioc (0:ℝ) 1) : Test (fun a => cost a b) (control b) := by
  refine ⟨(control_pos hb).le,fun z => -Complex.log (H b z),?_,fun z hz => ?_,fun a ha => ?_⟩
  · exact ((show DifferentiableOn ℂ (H b) disc by unfold H; fun_prop).clog
      fun _ hz => Complex.mem_slitPlane_iff.mpr (Or.inl (H_pos hb hz))).neg
  · rw [norm_neg]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re,Complex.log_im]
    have hlo := (H_re hb hz).trans (Complex.re_le_norm _)
    have h₁ := log_le_log hb.1 hlo
    have h₂ := log_le_sub_one_of_pos (hb.1.trans_le hlo)
    have h₃ := (Complex.abs_arg_le_pi (H b z)).trans Real.pi_le_four
    unfold control
    rcases le_total (log ‖H b z‖) 0 with h|h
    · rw [abs_of_nonpos h]; linarith
    · rw [abs_of_nonneg h]; linarith only [h₂,h₃,H_bound hb hz,log_nonpos hb.1.le hb.2]
  have he : 0 ≤ Stability.norm a b := by
    unfold Stability.norm
    linarith [mul_le_of_le_one_right ha.1 hb.2,hb.1]
  dsimp only
  rw [H_left,cost,Complex.ofReal_neg,Complex.ofReal_log he]

theorem log_right (hb : b ∈ Ioc (0:ℝ) 1) : Test (fun a => cost b a) (control b) := by
  have he : (fun a => cost b a) = (fun a => cost a b) := by
    ext a
    unfold cost Stability.norm
    rw [mul_comm b a,add_comm b a]
  rw [he]
  exact log_left hb

end
end ThreeSat.Reference
