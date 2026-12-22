module
public import MeasurePort
public import ThreeSat.Polarized.Exchange
import all ThreeSat.Polarized.Exchange
public import ThreeSat.Polarized.Cost
import all ThreeSat.Polarized.Cost
@[expose] public section


/-! Identification of the two comparison multipliers. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


def erase (t : Rear) : Rear := ⟨(t.val.re:ℂ),t.property⟩
def blend (E : Experiment) (r : ℝ≥0) (t : Rear) :=
  (2*exp (level E r unit t)+11/10*exp (level E r unit (erase t)))/3

theorem bal_phase (p : Pair) (t : Rear) :
    phase (balance p) t = phase p (erase t) := by
  have he (a : Factor) :
      lift a (erase t) = (a.val * a.val^t.val.re : ℝ) := by
    simp only [lift,erase,wave,Complex.ofReal_mul,Complex.ofReal_cpow a.2.1.le]
  change lift (center p) t * conj (lift (center p) t) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase,he,he,Complex.conj_ofReal,← Complex.ofReal_mul,
    lift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (center p).2.1,
    wave,Complex.norm_cpow_eq_rpow_re_of_pos (center p).2.1,mul_pow,← Real.rpow_mul_natCast
      (center p).2.1.le,mul_comm _ ((2:ℕ):ℝ),Real.rpow_natCast_mul (center p).2.1.le]
  have hw : (center p).val^2 = p.1.val*p.2.val :=
    Real.sq_sqrt (mul_nonneg p.1.2.1.le p.2.2.1.le)
  rw [hw,Real.mul_rpow p.1.2.1.le p.2.2.1.le]
  congr 1; ring

variable {E : Experiment} {P : Process} {r : ℝ≥0}
    (h : E.Calibrated) (hp : (E.sign r).prior = P.data.μ.map lack)
include h hp

theorem expect_lift (t : Rear) :
    out (E.sign r) unit t = ∫ a, lift a t ∂P.data.μ := by
  rw [out_unit (h.sign _),hp,integral_map lack_meas.aemeasurable
    (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))]
  simp only [lack,lift,sub_sub_cancel]

theorem expect_phase (t : Rear) :
    Mean P.data.law (fun p => (phase p t).re) (exp (level E r unit t)) := by
  have hi : Integrable (fun a => lift a t) P.data.μ :=
    (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable
      (by unfold lift wave; fun_prop)) (ae_of_all _ fun a => lift_le a _)
  have hc : Integrable (fun a => conj (lift a t)) P.data.μ := by
    refine hi.norm.mono' (Measurable.aestronglyMeasurable
      (by unfold lift wave; fun_prop)) (ae_of_all _ fun a => ?_)
    exact (Complex.norm_conj _).le
  have he : Integrable (fun p => phase p t) P.data.law := hi.mul_prod hc
  rw [level_eq,expect_lift h hp]
  refine ⟨he.re,(integral_re he).trans ?_⟩
  simp only [phase]
  rw [Data.law,integral_prod_mul (fun a => lift a t) (fun a => conj (lift a t)),
    integral_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem expect_balanced (t : Rear) :
    Mean (P.data.law.map balance) (fun p => (phase p t).re) (exp (level E r unit (erase t))) := by
  have hh := expect_phase h hp (erase t)
  have hm : Measurable (fun p => (phase p t).re) :=
    by unfold phase lift wave; fun_prop
  refine ⟨?_,?_⟩
  · rw [integrable_map_measure hm.aestronglyMeasurable bal_m.aemeasurable]
    simp only [Function.comp_def,bal_phase]
    exact hh.integrable
  rw [integral_map bal_m.aemeasurable hm.aestronglyMeasurable]
  simp_rw [bal_phase,hh.eq]

omit h hp in
theorem full_int (E : Experiment) (μ : Measure Pair) [IsProbabilityMeasure μ] :
    Integrable (fun p => full (U p) (W p) E) μ := by
  refine (integrable_const (∫ z, xGap z ∂E.law)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (f:=fun n p => short n (U p) (W p) E)
      (fun n => ((short_m E n).comp (U_measurable.prodMk W_measurable)).aestronglyMeasurable)
      (ae_of_all _ fun p => short_lim (legal p) E)
  exact le_of_tendsto (short_lim (legal p) E).norm
    (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact short_bound (legal p) E n)

theorem blend_mean (F : Frame) :
    Mean F.law (fun z => blend E r z.2 * raw E z) (∫ p, fullValue E p ∂P.data.law) := by
  letI : IsProbabilityMeasure (P.data.law.map balance) :=
    Measure.isProbabilityMeasure_map bal_m.aemeasurable
  have hh := averaged F E (expect_phase h hp)
  have hb := averaged F E (expect_balanced h hp)
  refine (((hh.scale 2).add (hb.scale (11/10))).div 3).congr
    (fun z => by unfold blend; ring) ?_
  have hi := full_int E (P.data.law.map balance)
  have hm := hi.aestronglyMeasurable
  rw [integrable_map_measure hm bal_m.aemeasurable] at hi
  rw [integral_map bal_m.aemeasurable hm]
  exact ((((Mean.of_int (full_int E P.data.law)).scale 2).add
    ((Mean.of_int hi).scale (11/10))).div 3).eq.symm

end ThreeSat.Polarized
