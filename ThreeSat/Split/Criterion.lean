module
public import ThreeSat.Split.Multiplier
import all ThreeSat.Split.Multiplier
@[expose] public section


/-! Sufficient finite-dimensional comparison at the uninformative
endpoint. No basis completeness beyond the real norm identity is needed. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Split

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open ThreeSat.Binomial

namespace Design

def Positive (T : Design) (F : Frame) (E D : Experiment) (r : ℝ≥0) : Prop :=
  ∀ y, T.cap * dot T.S (T.amps y) (T.amps y) ≤
    ∑ i ∈ T.S, y i ^ 2 + ∫ z, T.kernel E D r y z ∂F.law

variable {E D : Experiment} {r : ℝ≥0} {F : Frame} {T : Design}

theorem finite (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hr : 0 < (r:ℝ)) (hc : T.Covers E D r)
    (hw : T.Positive F E.warning D.warning r) :
    (∫ z, liftAt E.warning D.warning r z ∂F.law) ≤ 2*(r:ℝ)*totalCost E D := by
  obtain ⟨y,c,hc',hj⟩ := hc.bound hr h d hp
  have he : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  have ha : E.warning.Calibrated := h.power 1
  have hb : D.warning.Calibrated := d.power 1
  have hmid := Mean.of_int (T.kernel_i F ha hb r y)
  have hl := Mean.of_int (turn_mean F r (unit_eq ha hb he)).integrable
  have hd := ((hl.scale (4*T.τ/(2*(r:ℝ))^2)).add (hmid.scale T.τ)).mono
    ((hc' F).add ((poly_norm F T.S (T.amps y)).scale (T.τ*T.cap)))
    (T.point ha hb he hr y)
  apply le_of_mul_le_mul_left _
    (div_pos (mul_pos (by norm_num : (0:ℝ) < 4) T.pos)
      (sq_pos_of_pos (by positivity : 0 < 2*(r:ℝ))))
  rw [show 4*T.τ/(2*(r:ℝ))^2*(2*(r:ℝ)*totalCost E D) =
      4*T.τ/(2*(r:ℝ))*totalCost E D by field_simp]
  linarith only [hd,hj,mul_le_mul_of_nonneg_left (hw y) T.pos.le]

theorem sufficient {P : Process} {a : ℝ} (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : 0 < (P.rate:ℝ)) (he : (P.rate:ℝ) = 3*a/2) (hb : Balanced P a)
    (hc : T.Covers E (diag E) P.rate)
    (hw : T.Positive F E.warning (diag E).warning P.rate) :
    E.difference P.rate a ≤ 0 := by
  rw [blind_tangent F h hp he hb]
  exact sub_nonpos.mpr (finite h (diag_cal _) (diag_prior E).symm hr hc hw)

end Design
end ThreeSat.Split

