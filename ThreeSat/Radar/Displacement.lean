module
public import ThreeSat.Radar.Observation
import all ThreeSat.Radar.Observation
public import ThreeSat.Radar.Front
import all ThreeSat.Radar.Front
public import ThreeSat.Radar.Rear
import all ThreeSat.Radar.Rear
public import ThreeSat.Mellin.Real
import all ThreeSat.Mellin.Real
@[expose] public section


/-! Transform bound on the complete finite mesh, before rounding
the reference survey. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Euclid (Cap)

theorem front_valid : Valid true frontData := by
  refine ⟨frontData_ready,frontData_run,limited (shape_ok form_left).2.1 front_op,?_⟩
  intro h; contradiction

theorem rear_valid : Valid false rearData :=
  ⟨rearData_ready,rearData_run,limited (shape_ok form_right).2.1 rear_op,fun _ => sum_eta⟩

def rowLevel (A B : Chart) (E : Experiment) (r : ℝ≥0) (k l : ℕ) :=
  level E.warning r (colS (beam A k)) (colT (beam B l))

def defect (A B : Chart) (E D : Experiment) (r : ℝ≥0) (Z : Mat) (k l : ℕ) :=
  root A B k l * (rowLevel A B E r k l - rowLevel A B D r k l) -
    2*(r:ℝ) * U A B (zw (C E) Z) k l

variable {E D : Experiment} {P : Process} {A B : Chart}

theorem difference (A B : Chart) (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = D.prior) (r : ℝ≥0) :
    defect A B E D r (C D) =
      fun k l => 2*(r:ℝ) * (noise A B D k l - noise A B E k l) := by
  have hw : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  have he : zw (C E) (C D) = fun i j => baseObs E i j - baseObs D i j := by
    funext i j
    simp only [baseObs,zw,reference,prior,Experiment.b,hp]; ring
  funext k l
  have hl := level_step r (h.power 1) (d.power 1) hw (pair A B k l)
  change level E.warning r (colS (beam A k)) (colT (beam B l)) -
    level D.warning r (colS (beam A k)) (colT (beam B l)) = _ at hl
  rw [defect,rowLevel,rowLevel,hl,he,U_sub]
  unfold noise Experiment.warning; ring

theorem displacement [P.data.Bounds] (ha : Valid true A) (hb : Valid false B)
    (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = P.data.ν)
    (hd : D.prior = P.data.ν) (hr : 2*(P.rate:ℝ) ≤ 13) :
    Cap A.size B.size (defect A B E D P.rate (C D)) (624/10^9) := by
  rw [difference A B h d (hp.trans hd.symm)]
  exact (((noise_bound ha hb d hd).sub (noise_bound ha hb h hp)).scale
    (by positivity : 0 ≤ 2*(P.rate:ℝ))).mono (by linarith only [hr])

end ThreeSat.Radar
