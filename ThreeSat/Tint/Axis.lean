module
public import SatPole
import all SatPole
public import ThreeSat.Tint.Anchor
import all ThreeSat.Tint.Anchor
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Tint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind


variable {E : Experiment} {r : ℝ≥0}

theorem axis_unit (h : E.Calibrated) (r : ℝ≥0) (t : Rear) :
    level E r Mellin.unit t = Phase.value E.prior r (1+t.val) := by
  have he := Mellin.unit_eq h (diag_cal E) (diag_prior E).symm t
  rw [level,he,← level,Phase.diagonal]; rfl

theorem axis_erase (h : E.Calibrated) (r : ℝ≥0) (t : Rear) :
    level E r Mellin.unit (Polarized.erase t) = Analytic.ceiling E r (t.val.re+1) := by
  rw [axis_unit h,add_comm,← Complex.ofReal_one]
  change Phase.value E.prior r ((t.val.re:ℂ)+↑(1:ℝ)) = _
  rw [← Complex.ofReal_add]
  exact Phase.real_val _ _ _

theorem axis_hard (h : E.Calibrated) (r : ℝ≥0) (s : Front) (t : Rear) :
    level (hard E).warning r s t = Phase.value E.warning.prior r (1+t.val) := by
  rw [level,hard_out h,← level,axis_unit (show E.warning.Calibrated from h.power 1)]

theorem axis (h : E.Calibrated) (r : ℝ≥0) (pol : Bool) (p q : Key) :
    level (anchor E pol).warning r (rowS D0 p) (rowT D0 q) =
      Phase.value E.warning.prior r (Phase.arg D0 (rank pol p q) (drift pol p q)) := by
  cases pol
  · rw [anchor,if_neg (by decide : false ≠ true),diag_warning]
    exact Phase.axis _ _ _ _
  rw [anchor,if_pos rfl,axis_hard h]
  apply Phase.flip
  · simp only [rowT,Spectrum.tail,Spectrum.node,Complex.add_re,Complex.one_re,Phase.arg,
      rank,if_true]; push_cast; ring
  change |(1+(rowT D0 q).val).im| = |(((1+2*q.2).natAbs:ℕ):ℝ)/(2*D0)|
  rw [Complex.add_im,Complex.one_im,zero_add]
  change |abscissa D0 q.2| = _
  have hh (y : ℤ) : (y.natAbs:ℝ) = |(y:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [show abscissa D0 q.2=(1+2*(q.2:ℝ))/(2*D0) by unfold abscissa; ring,
    abs_div,abs_div,hh,abs_abs]
  push_cast
  try rfl

theorem axes {pol : Bool} {p q : Key}
    (hp : p.1 ≤ 40) (hq : q.1 ≤ 40) (hs : |1+2*p.2| ≤ 364) (ht : |1+2*q.2| ≤ 364) :
    rank pol p q < J ∧ drift pol p q < K := by
  unfold rank drift J K
  rw [abs_le] at hs ht
  split <;> constructor <;> omega

end ThreeSat.Tint
