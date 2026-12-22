module
public import ThreeSat.Analytic.Test
import all ThreeSat.Analytic.Test
@[expose] public section


/-! Conditional square-root concavity and bounds on the exponent.
The parameter q is the real part of the denominator power plus 1/2. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

def priorPower (E : Experiment) (q : ℝ) :=
  ∫ u : Msg, (1-u.val)^q ∂E.prior

variable {E : Experiment} {r : ℝ≥0} {q : ℝ}

theorem prior_mean (E : Experiment) (hq : -1 ≤ q) :
    Mean E.law (fun p => pre p^q) (priorPower E q) := by
  refine ⟨E.finite.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p => ?_),?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (pre_ok p).1.le _)]
    exact (Real.rpow_le_rpow_of_exponent_ge (pre_ok p).1 (pre_ok p).2 hq).trans_eq
      (Real.rpow_neg_one _)
  rw [priorPower,Experiment.prior,integral_map measurable_fst.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  rfl

theorem prior_le (E : Experiment) (hq : 0 ≤ q) : priorPower E q ≤ 1 :=
  (prior_mean E (by linarith : -1 ≤ q)).mono (Mean.const E.law 1) (fun p =>
    Real.rpow_le_one (pre_ok p).1.le (pre_ok p).2 hq)

theorem weighted (h : E.Calibrated) (hq : -1 ≤ q) :
    Mean E.law (fun p => post p * pre p^q) (priorPower E (q+1)) := by
  have hw := Coordinate.general h (f:=fun a => (1-a.val)^q) (by fun_prop)
    (prior_mean E hq).integrable
  refine ((prior_mean E (by linarith : -1 ≤ q+1)).sub hw).congr (fun p => ?_) (sub_zero _)
  rw [Real.rpow_add_one (pre_ok p).1.ne']
  change _ - (X p-x p)*pre p^q = _
  unfold post pre; ring

theorem sqrt_test (p : Point) (t : Rear) :
    √(post p)*‖wave t.val (pre p)‖ ≤
      (pre p^(t.val.re+1/2)+post p*pre p^(t.val.re-1/2))/2 := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_pos (pre_ok p).1,
    Real.rpow_add (pre_ok p).1,Real.rpow_sub (pre_ok p).1,← Real.sqrt_eq_rpow]
  have hw := sq_nonneg (√(pre p) - √(post p))
  rw [sub_sq,Real.sq_sqrt (pre_ok p).1.le,Real.sq_sqrt (post_ok p).1] at hw
  have hh := Real.sqrt_pos.mpr (pre_ok p).1
  field_simp
  have he := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (pre_ok p).1.le t.val.re)
  rw [Real.sq_sqrt (pre_ok p).1.le]
  linarith only [he]

theorem amplitude (h : E.Calibrated) (s : Front) (t : Rear) :
    ‖out E s t‖ ≤ priorPower E (t.val.re+1/2) := by
  have hu := weighted h (show -1 ≤ t.val.re-1/2 by linarith [t.2])
  rw [show t.val.re-1/2+1=t.val.re+1/2 by ring] at hu
  have hw := ((prior_mean E (show -1 ≤ t.val.re+1/2 by linarith [t.2])).add hu).div 2
  rw [show ∀ x : ℝ, (x+x)/2=x by intro x; ring] at hw
  refine (norm_integral_le_integral_norm _).trans ((Mean.of_int (char_int E s t).norm).mono hw ?_)
  intro p
  rw [character,norm_mul]
  exact (mul_le_mul_of_nonneg_right (front_sqrt s p) (norm_nonneg _)).trans (sqrt_test p t)

theorem amplitude_one (h : E.Calibrated) {s : Front} (hs : 1 ≤ s.val.re) (t : Rear) :
    ‖out E s t‖ ≤ priorPower E (t.val.re+1) := by
  have hu := weighted h (show -1 ≤ t.val.re by linarith [t.2])
  refine (norm_integral_le_integral_norm _).trans ((Mean.of_int (char_int E s t).norm).mono hu ?_)
  intro p
  rw [character,norm_mul,wave,Complex.norm_cpow_eq_rpow_re_of_nonneg
    (post_ok p).1 (front_pos s).ne',wave,Complex.norm_cpow_eq_rpow_re_of_pos (pre_ok p).1]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge' (post_ok p).1
    (post_ok p).2 zero_le_one hs).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (pre_ok p).1.le _)

theorem unit_out (h : E.Calibrated) (s : Front) (t : Rear) : ‖out E s t‖ ≤ 1 :=
  (amplitude h _ _).trans (prior_le E (by linarith [t.2]))

theorem level_nonpos (h : E.Calibrated) (r : ℝ≥0) (s : Front) (t : Rear) :
    level E r s t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
  (sub_nonpos.mpr ((Complex.re_le_norm _).trans (unit_out h _ _)))

def ceiling (E : Experiment) (r : ℝ≥0) (q : ℝ) :=
  2*(r:ℝ)*(priorPower E q-1)

theorem level_cap (h : E.Calibrated) (r : ℝ≥0) (s : Front) (t : Rear) :
    level E r s t ≤ ceiling E r (t.val.re+1/2) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_right ((Complex.re_le_norm _).trans
    (amplitude h s t)) _) (by positivity)

theorem level_cap_one (h : E.Calibrated) (r : ℝ≥0) {s : Front}
    (hs : 1 ≤ s.val.re) (t : Rear) :
    level E r s t ≤ ceiling E r (t.val.re+1) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_right ((Complex.re_le_norm _).trans
    (amplitude_one h hs t)) _) (by positivity)

end ThreeSat.Analytic

