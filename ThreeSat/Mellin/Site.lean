module
public import ThreeSat.Mellin.Analytic
import all ThreeSat.Mellin.Analytic
public import ThreeSat.Mellin.Exponential
import all ThreeSat.Mellin.Exponential
@[expose] public section


/-! Spectral representation at the fully revealing endpoint. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


variable (F : Frame) (E : Experiment) (r : ℝ≥0)

theorem part_int : Integrable (part E r) F.law := by
  let c := ∫ p, xGap p ∂(E.sign r).law
  have hc : 0 ≤ c := integral_nonneg (fun p => (xg p).le)
  have he (z : Node) : exp (level E r unit z.2) ≤ c^2 := by
    rw [level_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (out_bound (E.sign r) unit z.2) 2
  have hm : Measurable (part E r) := by
    have hl := level_m E r
    have hi := hl.comp (show Measurable (fun z : Node => (unit,z.2)) from
      measurable_const.prodMk measurable_snd)
    have ho := osc_m E
    have hh := ho.const_mul (r:ℂ)
    have hx := (Measurable.const_mul hi.exp 2).mul
      (Complex.measurable_re.comp ((hh.cexp.sub
        (measurable_const (a := (1:ℂ)))).sub hh))
    exact hx
  let b := ‖(r:ℂ)‖*(2*(∫ p, xGap p ∂E.law))
  have hb (z : Node) : ‖(r:ℂ)*osc E z.1 z.2‖ ≤ b :=
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (osc_bound E z.1 z.2) (norm_nonneg _))
  have hi := ((F.parseval E).integrable.const_mul (‖(r:ℂ)‖^2)).const_mul (exp b)
  refine (hi.const_mul (2*c^2)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  rw [part,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*exp _)]
  have hw := (Complex.abs_re_le_norm _).trans (rest_bound (hb z))
  rw [norm_mul,mul_pow] at hw
  exact mul_le_mul (mul_le_mul_of_nonneg_left (he z) (by norm_num)) hw
    (abs_nonneg _) (by positivity)

theorem part_zero : Mean F.law (part E r) 0 := by
  refine ⟨part_int F E r,?_⟩
  rw [Frame.law,integral_prod_symm _ (part_int F E r)]
  have he (t : Rear) : (∫ s, part E r (s,t) ∂F.σ) = 0 := by
    obtain ⟨hi,h⟩ := rest_osc F E t (r:ℂ)
    simp only [part]
    rw [integral_const_mul]
    have he := (integral_re hi).trans (congrArg Complex.re h)
    exact (congrArg (fun x : ℝ => 2 * exp (level E r unit t) * x) he).trans (mul_zero _)
  simp_rw [he]
  simp

theorem site_mean : Mean F.law (charge E r) (E.sign r).square :=
  ((F.parseval (E.sign r)).add (part_zero F E r)).congr (fun z => (charge_eq E r z).symm)
    (add_zero _)

theorem information (F : Frame) {E : Experiment} {P : Process} {a : ℝ}
    (h : E.Calibrated) (hp : E.prior = P.data.ν) (hr : (P.rate:ℝ) = 3*a/2) :
    E.difference P.rate a = (∫ z, charge E.warning P.rate z ∂F.law) -
      2*(P.rate:ℝ)*E.cost := by
  rw [(site_mean F _ _).eq,Experiment.identity h hp hr]
  rfl

end ThreeSat.Mellin
