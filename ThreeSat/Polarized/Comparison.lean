module
public import ThreeSat.Polarized.Chord
import all ThreeSat.Polarized.Chord
public import ThreeSat.Polarized.Soft
import all ThreeSat.Polarized.Soft
@[expose] public section


/-! Reduction of the revealing endpoint to a scalar test of the
survey. This proof works for arbitrary calibrated observations. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


variable {E : Experiment} {r : ℝ≥0} {P : Process} {a : ℝ}

theorem pointwise (hr : 2*(r:ℝ) ≤ β) (hh : height E ≤ 7/1000) (z : Node) :
    charge E r z ≤ (r:ℝ)^2*(blend E r z.2 * raw E z) := by
  refine (chord _ _).trans ?_
  have he := soft_cap hr hh z.1 z.2
  have hd : level E r z.1 z.2-level E r unit z.2 = 2*(r:ℝ)*linear E z := by
    simp only [level,linear,osc,Complex.sub_re]; ring
  rw [hd]
  have hw := mul_le_mul_of_nonneg_left he (sq_nonneg (2*(r:ℝ)*linear E z))
  unfold raw blend
  linarith only [hw]

theorem comparison (F : Frame) (hc : SchurCheck P)
    (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : 2*(P.rate:ℝ) ≤ β) (he : (P.rate:ℝ) = 3*a/2) (hh : height E.warning ≤ 7/1000) :
    E.difference P.rate a ≤ 0 := by
  have hd := blend_mean (E:=E.warning) (h.power 1) (Experiment.field_prior hp) F
  have hu := (site_mean F E.warning P.rate).mono (hd.scale ((P.rate:ℝ)^2)) (pointwise hr hh)
  have hn := hd.nonneg fun z => by
    rw [raw,blend,show 2*linear E.warning z*linear E.warning z =
      2*linear E.warning z^2 by ring]
    positivity
  have hx := (mul_le_mul_of_nonneg_right hr hn).trans (form_bound h hp hc)
  rw [Experiment.identity h hp he,Experiment.field]
  linarith only [hu,mul_le_mul_of_nonneg_left hx P.rate.coe_nonneg]

end ThreeSat.Polarized

