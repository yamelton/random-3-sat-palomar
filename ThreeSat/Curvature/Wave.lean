module
public import ThreeSat.Curvature.Root
import all ThreeSat.Curvature.Root
@[expose] public section


/-! A common curvature bound for all numerator frequencies,
including the half-integer line. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Blind

def value (s : Front) (b : ℂ) (v : ℝ) := (wave s.val v * b).re
def slopeV (s : Front) (b : ℂ) (v : ℝ) := (s.val * wave (s.val-1) v * b).re
def curve (s : Front) (b : ℂ) (v : ℝ) :=
  (s.val * (s.val-1)*wave (s.val-2) v*b).re
def coeff (s : Front) := ‖s.val*(s.val-1)‖

theorem upper_wave (s : Front) (b : ℂ) {p v : ℝ} (hp : p ∈ Ioc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    value s b v - value s b p - slopeV s b p*(v-p) ≤
      4*coeff s * ‖b‖ * loss (1/2) v p := by
  refine below (h:=curve s b) ?_ ?_ ?_ (by norm_num) ?_ hp hv
  · intro y hy
    have hc := (Complex.continuousAt_cpow_const_of_re_pos
      (z:=(y:ℂ)) (Or.inl hy.1) (front_pos s)).comp
      (Complex.continuous_ofReal.continuousAt (x:=y))
    exact (Complex.continuous_re.continuousAt.comp (hc.mul continuousAt_const)).continuousWithinAt
  · intro y hy
    have hh := ((((hasDerivAt_id' (y:ℂ)).cpow_const
      (c:=s.val) (Complex.ofReal_mem_slitPlane.mpr hy.1))).mul_const b).real_of_complex
    simpa only [mul_one] using! hh
  · intro y hy
    have hh := ((((hasDerivAt_id' (y:ℂ)).cpow_const
      (c:=s.val-1) (Complex.ofReal_mem_slitPlane.mpr hy.1)).const_mul s.val).mul_const b).real_of_complex
    unfold slopeV
    simpa only [mul_one,show s.val-1-1=s.val-2 by ring,mul_assoc,curve,wave] using hh
  intro y hy
  rw [curve]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,wave,Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
  have hw := Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le
    (show (1:ℝ)/2-2 ≤ (s.val-2).re by simpa using s.property)
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (norm_nonneg (s.val*(s.val-1)))) (norm_nonneg b)]

theorem second_test (t : Rear) (p : Point) :
    ‖wave t.val (pre p)‖ ≤ rootWeight p := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_pos (pre_ok p).1,root_power]
  exact Real.rpow_le_rpow_of_exponent_ge (pre_ok p).1 (pre_ok p).2 t.2

theorem slope_bound (s : Front) (t : Rear) (p : Point) :
    ‖slopeV s (wave t.val (pre p)) (pre p)‖ ≤ ‖s.val‖*xGap p := by
  rw [slopeV,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  have he : ‖wave (s.val-1) (pre p)‖ ≤ rootWeight p := by
    rw [wave,Complex.norm_cpow_eq_rpow_re_of_pos (pre_ok p).1,root_power]
    exact Real.rpow_le_rpow_of_exponent_ge (pre_ok p).1 (pre_ok p).2 (by
      simp only [Complex.sub_re,Complex.one_re]; linarith only [s.2])
  rw [norm_mul,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul he (second_test t p) (norm_nonneg _) (sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (xg p).le)

theorem slope_mean {E : Experiment} (h : E.Calibrated) (s : Front) (t : Rear) :
    Mean E.law (fun p => (X p-x p)*slopeV s (wave t.val (pre p)) (pre p)) 0 := by
  let f (a : Msg) := slopeV s (wave t.val (1-a.val)) (1-a.val)
  have hm : Measurable f := by unfold f slopeV wave; fun_prop
  exact Coordinate.general h hm <| (E.finite.const_mul ‖s.val‖).mono'
    (hm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ (slope_bound s t))

theorem value_mean (E : Experiment) (s : Front) (t : Rear) :
    Mean E.law (fun p => value s (wave t.val (pre p)) (post p)) (out E s t).re :=
  ⟨(char_int E s t).re,integral_re (char_int E s t)⟩

theorem upper_out {E : Experiment} (h : E.Calibrated) {c : ℝ}
    (hc : Mean E.law (charge (1/2)) c) (s : Front) (t : Rear) :
    (out E s t).re - (out (diag E) s t).re ≤ 4*coeff s*c := by
  have hw := (value_mean E s t).sub (reset_mean (E:=E)
    (by unfold value wave; fun_prop) (value_mean (diag E) s t))
  rw [← add_zero ((out E s t).re - _)]
  refine (hw.add (slope_mean h s t)).mono (hc.scale (4*coeff s)) ?_
  intro p
  have he := upper_wave s (wave t.val (pre p)) (pre_ok p) (post_ok p)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (second_test t p) (show 0 ≤ 4*coeff s by unfold coeff; positivity))
    (loss_nonneg (by norm_num : (0:ℝ) < 1/2) (by norm_num) (pre_ok p) (post_ok p))
  change value s _ (post p)-value s (wave t.val (pre p)) (pre p)+_ ≤ _
  rw [charge]
  rw [show post p-pre p= -(X p-x p) by unfold post pre; ring] at he
  linarith only [he,hh]

theorem close_level {E : Experiment} {P : Process} (h : E.Calibrated)
    (hp : E.prior = P.data.ν) (hs : shortfall E.warning ≤ 4/10000)
    (s : Front) (t : Rear) :
    level E.warning P.rate s t ≤ level (diag E).warning P.rate s t +
      2*(P.rate:ℝ)*(26/10000)*coeff s := by
  obtain ⟨c,hc,hm⟩ := charge_small h hp hs
  have hh := (upper_out (E:=E.warning) (h.power 1) hm s t).trans
    (mul_le_mul_of_nonneg_left hc (by unfold coeff; positivity))
  rw [level,level,diag_warning]
  linarith only [mul_le_mul_of_nonneg_left hh P.rate.coe_nonneg]

end ThreeSat.Curvature
