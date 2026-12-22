module
public import ThreeSat.Polarized.Average
import all ThreeSat.Polarized.Average
@[expose] public section


/-! A bound on the exponent using a single real moment. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


def soft (p : Point) := (√(post p)-post p)*√(pre p)⁻¹
def height (E : Experiment) := ∫ p, soft p ∂E.law

theorem soft_pos (p : Point) : 0 ≤ √(post p)-post p :=
  sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (post_ok p).1 (post_ok p).2))

theorem soft_nn (p : Point) : 0 ≤ soft p := mul_nonneg (soft_pos p) (by positivity)

theorem rear_sqrt (p : Point) (t : Rear) :
    ‖wave t.val (pre p)‖ ≤ √(pre p)⁻¹ := by
  exact Real.le_sqrt_of_sq_le (rear_sq (pre_ok p) _)

theorem soft_mean (E : Experiment) : Mean E.law soft (height E) := by
  refine Mean.of_int <| E.finite.mono' (Measurable.aestronglyMeasurable
    (by unfold soft; fun_prop)) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (soft_nn p),soft]
  have hw : √(post p) - post p ≤ 1 := (sub_le_self _ (post_ok p).1).trans
    (Real.sqrt_le_one.mpr (post_ok p).2)
  refine (mul_le_of_le_one_left (by positivity) hw).trans ?_
  rw [Real.sqrt_inv]
  exact one_div_le_one_div_of_le (pre_ok p).1
    (show pre p ≤ √(pre p) by
      exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (pre_ok p).1.le (pre_ok p).2))
    |> (by simpa only [one_div] using! ·)

theorem absolute_wave (t : Rear) (p : Point) :
    wave (erase t).val (pre p) = (‖wave t.val (pre p)‖:ℂ) := by
  rw [wave,wave,erase,Complex.norm_cpow_eq_rpow_re_of_pos (pre_ok p).1,
    Complex.ofReal_cpow (pre_ok p).1.le]

theorem front_sqrt (s : Front) (p : Point) :
    ‖wave s.val (post p)‖ ≤ √(post p) := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_nonneg (post_ok p).1 (front_pos s).ne',
    Real.sqrt_eq_rpow]
  rcases (post_ok p).1.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (front_pos s).ne',Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_ge h (post_ok p).2 s.2

theorem char_up (s : Front) (t : Rear) (p : Point) :
    (character s t p).re ≤ (character unit (erase t) p).re + soft p := by
  have he := (Complex.re_le_norm (character s t p)).trans
    (show ‖character s t p‖ ≤ √(post p)*‖wave t.val (pre p)‖ by
      rw [character,norm_mul]
      exact mul_le_mul_of_nonneg_right (front_sqrt _ _) (norm_nonneg _))
  refine he.trans ?_
  have hi : wave unit.val (post p) = post p := by simp [wave,Mellin.unit]
  rw [character,hi,absolute_wave,← Complex.ofReal_mul,Complex.ofReal_re,soft]
  linarith only [mul_le_mul_of_nonneg_left (rear_sqrt p t) (soft_pos p)]

theorem char_mean (E : Experiment) (s : Front) (t : Rear) :
    Mean E.law (fun p => (character s t p).re) (out E s t).re :=
  ⟨(char_int E s t).re,integral_re (char_int E s t)⟩

theorem level_up (E : Experiment) (r : ℝ≥0) (s : Front) (t : Rear) :
    level E r s t ≤ level E r unit (erase t) + 2*(r:ℝ)*height E := by
  have he := (char_mean E s t).mono ((char_mean E unit (erase t)).add
    (soft_mean E)) (char_up s t)
  unfold level
  linarith only [mul_le_mul_of_nonneg_left he r.coe_nonneg]

theorem soft_cap {E : Experiment} {r : ℝ≥0} (hr : 2*(r:ℝ) ≤ β)
    (hh : height E ≤ 7/1000) (s : Front) (t : Rear) :
    exp (level E r s t) ≤ 11/10*exp (level E r unit (erase t)) := by
  have hd : 2*(r:ℝ)*height E ≤ 9/100 :=
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) r.coe_nonneg)).trans (by
      unfold β at hr; linarith)
  have he : exp (9/100) ≤ 11/10 := by
    have hu := Real.add_one_le_exp (-(9/100))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hu
    linarith
  refine (exp_le_exp.mpr ((level_up _ _ _ _).trans (add_le_add_right hd _))).trans ?_
  rw [add_comm,exp_add]
  exact mul_le_mul_of_nonneg_right he (exp_pos _).le

end ThreeSat.Polarized
