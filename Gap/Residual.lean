module
public import ThreeSat.Split.Criterion
import all ThreeSat.Split.Criterion
@[expose] public section


/-! Keeping the coefficient of the squared norm through the Schur
complement. The witness is explicit so that its first coordinate
can be used in the bound. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Split.Design

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind
open ThreeSat.Mellin ThreeSat.Binomial

variable {E D : Experiment} {r : ℝ≥0} {F : Frame} {T : Design}

def Strict (T : Design) (F : Frame) (E D : Experiment) (r : ℝ≥0) : Prop :=
  ∀ y, T.cap * dot T.S (T.amps y) (T.amps y) + 1/1000 * (∑ i ∈ T.S, y i ^ 2) ≤
    ∑ i ∈ T.S, y i ^ 2 + ∫ z, T.kernel E D r y z ∂F.law

theorem strict_residual (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hr : 0 < (r:ℝ)) (hc : T.Covers E D r)
    (hw : T.Strict F E.warning D.warning r) :
    (∫ z, liftAt E.warning D.warning r z ∂F.law) - 2*(r:ℝ)*totalCost E D ≤
      -(1/1000)*(r:ℝ)^2*∑ i ∈ T.S, (T.input (Mellin.step E.warning D.warning) i)^2 := by
  let v := Mellin.step E.warning D.warning
  let y := T.input v
  have he : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  have ha : E.warning.Calibrated := h.power 1
  have hb : D.warning.Calibrated := d.power 1
  have hc' := residual F ha hb he T.S (T.amps y)
  have hj := entry_bound (k:=T.τ) (b:=4*T.τ/(2*(r:ℝ))) h d hp T.S (T.amps y) y
    (fun m _ => (T.ident v m).le.trans (hc.cost hr m)) (by
      intro m hm
      have hh := hc.cost hr m
      rw [levelD,scale,if_neg hm,zero_pow (by decide : 2≠0),mul_zero,add_zero,
        mul_assoc,mul_div_cancel_left₀ _ T.pos.ne'] at hh
      exact hh)
  have hmid := Mean.of_int (T.kernel_i F ha hb r y)
  have hl := Mean.of_int (turn_mean F r (unit_eq ha hb he)).integrable
  have hd := ((hl.scale (4*T.τ/(2*(r:ℝ))^2)).add (hmid.scale T.τ)).mono
    (hc'.add ((poly_norm F T.S (T.amps y)).scale (T.τ*T.cap)))
    (T.point ha hb he hr y)
  change _ ≤ -(1/1000)*(r:ℝ)^2*∑ i ∈ T.S, y i^2
  apply le_of_mul_le_mul_left _
    (div_pos (mul_pos (by norm_num : (0:ℝ) < 4) T.pos)
      (sq_pos_of_pos (by positivity : 0 < 2*(r:ℝ))))
  rw [mul_sub,show 4*T.τ/(2*(r:ℝ))^2*(2*(r:ℝ)*totalCost E D) =
      4*T.τ/(2*(r:ℝ))*totalCost E D by field_simp,
    ← mul_assoc _ (-(1/1000)*(r:ℝ)^2),
    show 4*T.τ/(2*(r:ℝ))^2*(-(1/1000)*(r:ℝ)^2) = -T.τ/1000 by field_simp; ring]
  linarith only [hd,hj,mul_le_mul_of_nonneg_left (hw y) T.pos.le]

end ThreeSat.Split.Design
