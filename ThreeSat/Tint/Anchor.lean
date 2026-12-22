module
public import ThreeSat.Tint.Table
import all ThreeSat.Tint.Table
public import ThreeSat.Midpoint.Grid
import all ThreeSat.Midpoint.Grid
public import ThreeSat.Thin.Derivative
import all ThreeSat.Thin.Derivative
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


def anchor (E : Experiment) (pol : Bool) := if pol then hard E else diag E
def order (pol : Bool) (i j : ℕ) := if pol then l j + 1 else n i + l j

variable {E : Experiment} {r : ℝ≥0} {P : Process} {a : ℝ}

theorem anchor_prior (E : Experiment) (pol : Bool) :
    (anchor E pol).prior = E.prior := by
  cases pol
  · exact diag_prior E
  exact prior_reveal E (left_mem_Icc.mpr zero_le_one)

theorem anchor_cal (h : E.Calibrated) (pol : Bool) :
    (anchor E pol).Calibrated := by
  cases pol
  · exact diag_cal E
  exact path_cal h (left_mem_Icc.mpr zero_le_one)

theorem first (i : ℕ) (hi : i < left.size) : 2 ≤ n i := ((shape_ok form_left).2.2 i hi).1

theorem order_pos (pol : Bool) {i : ℕ} (hi : i < left.size) (j : ℕ) :
    0 < order pol i j := by
  have he := first _ hi
  unfold order; split <;> omega

theorem anchor_c (E : Experiment) (pol : Bool) {i : ℕ} (hi : i < left.size) (j : ℕ) :
    C (anchor E pol) i j = E.b (order pol i j) := by
  cases pol
  · exact diag_c E _ _
  have hn := first _ hi
  obtain ⟨m,hm⟩ : ∃ m, n i=m+1 := ⟨n i-1, by omega⟩
  simp only [Packet.C,anchor,if_true,hard,hm,path_c,zero_mul,sub_zero,one_mul,zero_add,order]

theorem hard_out (h : E.Calibrated) (s : Front) (t : Rear) :
    out (hard E).warning s t = out E.warning Mellin.unit t := by
  have hc : (hard E).warning.Calibrated := (anchor_cal h true).power 1
  have hh : (hard E).warning.Hard := (path_hard E).power 1
  have hp : (hard E).warning.prior = E.warning.prior := by
    change (anchor E true).warning.prior = _
    rw [Experiment.warning_prior,Experiment.warning_prior,anchor_prior]
  rw [← unit_eq hc (show E.warning.Calibrated from h.power 1) hp]
  apply integral_congr_ae
  filter_upwards [((hard E).warning.hard_iff hc).mp hh] with p hx
  rcases hx with hx|hx <;> simp only [character,post,hx,sub_self,sub_zero,wave_zero,wave_one]

theorem hard_cost (E : Experiment) : totalCost E (hard E) = E.cost := by
  simp only [totalCost,fare,hard,path_c,zero_mul,sub_zero,one_mul,zero_add,
    Experiment.cost,Experiment.bill]

theorem identity (F : Frame) (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*a/2) (hb : Balanced P a) (pol : Bool) :
    E.difference P.rate a =
      (∫ z, liftAt E.warning (anchor E pol).warning P.rate z ∂F.law) -
        2*(P.rate:ℝ)*totalCost E (anchor E pol) := by
  cases pol
  · exact blind_tangent F h hp hr hb
  rw [anchor,if_pos rfl,hard_cost,information F h hp hr]
  simp only [liftAt,Mellin.charge,level,hard_out h]

end ThreeSat.Tint
