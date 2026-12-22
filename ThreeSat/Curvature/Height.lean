module
public import ThreeSat.Curvature.Tangent
import all ThreeSat.Curvature.Tangent
@[expose] public section


/-! The distance from the uninformative endpoint is an average
of pointwise nonnegative Jensen remainders. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Blind

def shortfall (E : Experiment) := H (diag E) - H E
def charge (q : ℝ) (p : Point) := loss q (post p) (pre p)*rootWeight p

theorem charge_nn {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (p : Point) :
    0 ≤ charge q p := mul_nonneg (loss_nonneg hq hu (pre_ok p) (post_ok p)) (sqrt_nonneg _)

theorem root_power (p : Point) : rootWeight p = pre p^(-(1:ℝ)/2) := by
  change √((pre p)⁻¹) = _
  rw [Real.sqrt_eq_rpow,Real.inv_rpow (pre_ok p).1.le,neg_div,Real.rpow_neg (pre_ok p).1.le]

theorem charge_norm (q : ℝ) (p : Point) :
    charge q p = pre p^(q-1/2) * (1+q*(post p/pre p-1)-(post p/pre p)^q) := by
  rw [charge,loss_norm q _ (pre_ok p).1 (post_ok p).1,root_power,neg_div,sub_eq_add_neg q,
    Real.rpow_add (pre_ok p).1]
  ring

theorem reset_mean {E : Experiment} {f : Point → ℝ} {a : ℝ}
    (hm : Measurable f) (h : Mean (diag E).law f a) :
    Mean E.law (fun p => f (reset p)) a := by
  obtain ⟨hi,he⟩ := h
  change Integrable f (E.law.map reset) at hi
  change (∫ p, f p ∂E.law.map reset) = a at he
  simp only [integrable_map_measure hm.aestronglyMeasurable reset_m.aemeasurable,
    integral_map reset_m.aemeasurable hm.aestronglyMeasurable] at hi he
  exact ⟨hi,he⟩

theorem correction {E : Experiment} (h : E.Calibrated) {q : ℝ} (hq : 1/2 ≤ q) :
    Mean E.law (fun p => (post p-pre p) * (q*pre p^(q-1)-1)*rootWeight p) 0 := by
  have he := ((prior_mean E (q:=q-1-1/2) (by linarith)).scale q).sub
    (Mean.of_int (root_int E))
  have hg := Coordinate.general h (f:=fun a => q*(1-a.val)^(q-1-1/2:ℝ) -
    √((1-a.val)⁻¹)) (by fun_prop) he.integrable
  refine (hg.scale (-1)).congr (fun p => ?_) (by simp)
  change -1*((X p-x p)*(q*pre p^(q-1-1/2:ℝ)-rootWeight p)) = _
  rw [root_power,neg_div,sub_eq_add_neg (q-1),Real.rpow_add (pre_ok p).1]
  rw [show post p - pre p = x p-X p by unfold post pre; ring]
  ring

theorem short_mean {E : Experiment} (h : E.Calibrated) :
    Mean E.law (charge ζ) (shortfall E/3) := by
  have he := reset_mean (E:=E) (f:=pointH) (by unfold pointH benefit rootWeight; fun_prop)
    (meanH (diag E))
  refine (((he.sub (meanH E)).div 3).add
    (correction h (q:=ζ) (by norm_num [ζ]))).congr (fun p => ?_) (add_zero _)
  have hw : pointH (reset p) = 3*(pre p^ζ-pre p)*rootWeight p := rfl
  rw [hw,pointH,benefit,charge,loss]
  ring

theorem short_nn {E : Experiment} (h : E.Calibrated) : 0 ≤ shortfall E := by
  linarith only [(short_mean h).nonneg (charge_nn (by norm_num [ζ]) (by norm_num [ζ]))]

theorem square_inverse (E : Experiment) :
    ∃ c ≤ (Coordinate.inv E)^2, Mean E.warning.law (fun p => xGap p^2) c := by
  have he := (Mean.of_int E.finite).prod (Mean.of_int E.finite)
  have hh (t : Duo) : xGap (conjunction t)^2 ≤ xGap t.1*xGap t.2 := by
    have hu : xGap (conjunction t) ≤ xGap t.2 := by
      convert! conjunction_gap t.swap using 1
      change (1-x t.1*x t.2)⁻¹ = (1-x t.2*x t.1)⁻¹
      rw [mul_comm]
    rw [sq]
    exact mul_le_mul (conjunction_gap t) hu (xg _).le (xg _).le
  have hm : Measurable (fun p => xGap p^2) := xGap_meas.pow_const _
  have hi := he.integrable.mono' (hm.comp conjunction_meas).aestronglyMeasurable
    (ae_of_all _ fun t => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hh t))
  have hj : Integrable (fun p => xGap p^2) E.warning.law :=
    (integrable_map_measure hm.aestronglyMeasurable conjunction_meas.aemeasurable).mpr hi
  refine ⟨_,?_,Mean.of_int hj⟩
  rw [Coordinate.inv,sq]
  change (∫ p, xGap p ^ 2 ∂(E.law.prod E.law).map conjunction) ≤ _
  rw [integral_map conjunction_meas.aemeasurable hm.aestronglyMeasurable]
  exact (Mean.of_int hi).mono he hh

end ThreeSat.Curvature
