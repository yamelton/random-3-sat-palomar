module
public import ThreeSat.Coordinate.Power
import all ThreeSat.Coordinate.Power
public import ThreeSat.Coordinate.Mass
import all ThreeSat.Coordinate.Mass
@[expose] public section


/-! The quantitative comparison on the whole polarized region
of the manuscript. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Coordinate

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized


def pointH (p : Point) := benefit (post p)*rootWeight p
def H (E : Experiment) := ∫ p, pointH p ∂E.law

theorem point_nn (p : Point) : 0 ≤ pointH p :=
  mul_nonneg (benefit_mem (post_ok p)).1 (sqrt_nonneg _)

theorem meanH (E : Experiment) : Mean E.law pointH (H E) := by
  refine Mean.of_int <| ((root_int E).const_mul 3).mono'
    (Measurable.aestronglyMeasurable (by unfold pointH benefit rootWeight; fun_prop))
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (point_nn p)]
  exact mul_le_mul_of_nonneg_right (benefit_mem (post_ok p)).2 (sqrt_nonneg _)

theorem H_nn (E : Experiment) : 0 ≤ H E := (meanH E).nonneg point_nn

theorem general {E : Experiment} (h : E.Calibrated) {f : Msg → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p : Point => f p.1) E.law) :
    Mean E.law (fun p => (X p-x p)*f p.1) 0 :=
  Extremum.general h hf (by
    rw [Experiment.prior,integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hi)

theorem bound {E : Experiment} (h : E.Calibrated) :
    height E ≤ H E + mass E / 200 := by
  have hh : Mean E.law (fun p => (X p-x p)*rootWeight p) 0 :=
    general h (f:=fun a => √((1-a.val)⁻¹)) (by fun_prop) (root_int E)
  have he := (meanH E).add (((mass_mean E).add hh).div 200)
  rw [add_zero] at he
  refine (soft_mean E).mono he (fun p => ?_)
  have hu := mul_le_mul_of_nonneg_right (scalar (post_ok p))
    (show 0 ≤ rootWeight p from Real.sqrt_nonneg _)
  have hp : soft p = (√(post p)-post p)*rootWeight p := rfl
  rw [hp,pointH]
  rw [show 1-post p=X p by unfold post; ring] at hu
  linarith only [hu]

theorem polarized {E : Experiment} {P : Process} [P.data.Bounds] {a : ℝ} (F : Frame)
    (hc : SchurCheck P) (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : 2*(P.rate:ℝ) ≤ β) (he : (P.rate:ℝ) = 3*a/2)
    (hh : H E.warning ≤ 5/1000) :
    E.difference P.rate a ≤ 0 := by
  refine Polarized.comparison F hc h hp hr he ((bound (E:=E.warning) (h.power 1)).trans ?_)
  linarith only [hh,pair_mass hp]

end ThreeSat.Coordinate
