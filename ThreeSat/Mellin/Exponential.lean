module
public import ThreeSat.Mellin.Remainder
import all ThreeSat.Mellin.Remainder
@[expose] public section


/-! The real exponential loss differs from a squared complex norm
by a term with vanishing integral. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def gap (x y : ℝ) := exp x - exp y - (x-y)*exp y
def level (E : Experiment) (r : ℝ≥0) (s : Front) (t : Rear) :=
  2*(r:ℝ) * ((out E s t).re - 1)
def charge (E : Experiment) (r : ℝ≥0) (z : Node) :=
  gap (level E r z.1 z.2) (level E r unit z.2)
def part (E : Experiment) (r : ℝ≥0) (z : Node) :=
  (2*exp (level E r unit z.2)) * (rest ((r:ℂ)*osc E z.1 z.2)).re

theorem gap_nonneg (x y : ℝ) : 0 ≤ gap x y := by
  have hw := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at hw
  unfold gap; linarith only [hw]

theorem level_eq (E : Experiment) (r : ℝ≥0) (s : Front) (t : Rear) :
    exp (level E r s t) = ‖out (E.sign r) s t‖^2 := by
  rw [out_sign,Complex.norm_exp,← Real.exp_nat_mul]
  simp [level,Complex.mul_re]
  ring_nf

theorem sign_factor (E : Experiment) (r : ℝ≥0) (s : Front) (t : Rear) :
    osc (E.sign r) s t = out (E.sign r) unit t * (Complex.exp (r*osc E s t)-1) := by
  unfold osc
  rw [out_sign,out_sign,mul_sub (Complex.exp _),mul_one,← Complex.exp_add]
  congr 2
  ring

theorem exp_square (z : ℂ) :
    ‖Complex.exp z - 1‖^2 =
      ‖Complex.exp z‖^2 - 1 - 2*z.re - 2*(rest z).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,rest]
  ring

theorem charge_eq (E : Experiment) (r : ℝ≥0) (z : Node) :
    charge E r z = ‖osc (E.sign r) z.1 z.2‖^2 + part E r z := by
  have he : out (E.sign r) z.1 z.2 =
      out (E.sign r) unit z.2 * Complex.exp (r*osc E z.1 z.2) := by
    have hh := sign_factor E r z.1 z.2
    unfold osc at hh ⊢
    linear_combination hh
  have hx : level E r z.1 z.2-level E r unit z.2 =
      2*((r:ℂ)*osc E z.1 z.2).re := by
    simp [level,osc,Complex.mul_re]
    ring
  rw [charge,gap,part,hx,level_eq,level_eq,he,norm_mul,mul_pow,sign_factor,norm_mul,mul_pow,
    exp_square]
  ring

theorem level_m (E : Experiment) (r : ℝ≥0) : Measurable (fun z : Node => level E r z.1 z.2) := by
  unfold level
  exact Measurable.const_mul (Complex.measurable_re.comp (out_m E) |>.sub measurable_const) _

end ThreeSat.Mellin
