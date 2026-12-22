module
public import ThreeSat.Mellin.Field
import all ThreeSat.Mellin.Field
public import ThreeSat.Blind.Diagonal
import all ThreeSat.Blind.Diagonal
@[expose] public section


/-! The value of the transform at exponent one is determined by the
prior, including for unbounded characters of the second factor. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


variable {E D : Experiment}

theorem prior_wave (E : Experiment) (t : Rear) :
    Integrable (fun u : Msg => wave t.val (1-u.val)) E.prior := by
  apply (integrable_map_measure (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))
    measurable_fst.aemeasurable).mpr
  refine E.finite.mono' (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))
    (ae_of_all _ fun p => rear_le (pre_ok p) t)

theorem shift_zero (h : E.Calibrated) (t : Rear) :
    (∫ p, ((X p:ℂ)-x p)*wave t.val (pre p) ∂E.law) = 0 := by
  have hh := prior_wave E t
  have hm : Measurable (fun u : Msg => wave t.val (1-u.val)) := by unfold wave; fun_prop
  have hu := Extremum.general h (Complex.measurable_re.comp hm) hh.re
  have hv := Extremum.general h (Complex.measurable_im.comp hm) hh.im
  let f (p : Point) := ((X p:ℂ)-x p)*wave t.val (pre p)
  have he (p : Point) : f p =
      ((X p-x p)*(wave t.val (pre p)).re:ℝ) +
      ((X p-x p)*(wave t.val (pre p)).im:ℝ)*Complex.I := by
    apply Complex.ext <;> simp [f,Complex.mul_re,Complex.mul_im]
  have hi : Integrable f E.law := by
    simp_rw [funext he]
    exact hu.integrable.ofReal.add (hv.integrable.ofReal.mul_const _)
  apply Complex.ext
  · have hw : (∫ p, f p ∂E.law).re = ∫ p, (f p).re ∂E.law := (integral_re hi).symm
    refine hw.trans (Eq.trans ?_ hu.eq)
    apply integral_congr_ae
    filter_upwards with p
    simp [f,Complex.mul_re,pre,x]
  · have hw : (∫ p, f p ∂E.law).im = ∫ p, (f p).im ∂E.law := (integral_im hi).symm
    refine hw.trans (Eq.trans ?_ hv.eq)
    apply integral_congr_ae
    filter_upwards with p
    simp [f,Complex.mul_im,pre,x]

theorem out_unit (h : E.Calibrated) (t : Rear) :
    out E unit t = ∫ u : Msg, ((1-u.val:ℝ):ℂ)*wave t.val (1-u.val) ∂E.prior := by
  have hi := char_int E unit t
  have he (p : Point) : character unit t p = (post p:ℂ)*wave t.val (pre p) := by
    simp [character,unit,wave]
  have hu : Integrable (fun p => (pre p:ℂ)*wave t.val (pre p)) E.law := by
    refine E.finite.mono' (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))
      (ae_of_all _ fun p => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pre_ok p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pre_ok p).2).trans (rear_le (pre_ok p) t)
  rw [Experiment.prior,integral_map measurable_fst.aemeasurable
    (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))]
  apply (sub_eq_zero.mp ?_).symm
  change (∫ p, (pre p:ℂ)*wave t.val (pre p) ∂E.law) - out E unit t = _
  rw [out,← integral_sub hu hi]
  refine Eq.trans ?_ (shift_zero h t)
  apply integral_congr_ae
  filter_upwards with p
  rw [he,← sub_mul,post,pre]
  push_cast
  ring

theorem unit_eq (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) (t : Rear) :
    out E unit t = out D unit t := by rw [out_unit h,out_unit d,hp]

end ThreeSat.Mellin

