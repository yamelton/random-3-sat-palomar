module
public import TrackStairValue.End
import all TrackStairValue.End
@[expose] public section


/-! The final cost comparison needs only the supplied integral majorant.
It may therefore use a separately proved estimate of the omitted samples. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace TrackSharpValue
open ThreeSat ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal
open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Mesh
open ThreeSat.Tint hiding Chart
open ThreeSat.Blind
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

open ThreeSat.Cascade (Band)

variable {E : Experiment} {J : Process} {P : Prior.PriorTable}
    {b : Band} {m : ℕ → ℕ} {A B : Chart} {M : Densities} {α : ℝ}

theorem ends [J.data.Bounds] (a : Limit.Data E J P) (_hg : Canonical M)
    (ht : (∫ z, liftAt E.warning (Tint.anchor E b.pol).warning J.rate z ∂(frame M).law) ≤
      TrackStairGrid.total b.r m (Midpoint.sampleGap A B E (Tint.anchor E b.pol) J.rate) +
        (b.omitted:ℝ)/10^12)
    (hρ : (J.rate:ℝ) = 3*α/2) (hα : Info.Balanced J α)
    (he : TrackStairValue.excess A B b m E J.rate ≤ -54/10^9) :
    E.difference J.rate α ≤ -54/10^9 := by
  have hr := Cascade.bounded a.phase.rate
  have hp := anchor_prior E b.pol
  have hw := (abs_le.mp (Packet.cost_error a.cal (anchor_cal a.cal b.pol)
    a.prior (hp.trans a.prior))).2
  rw [Tint.identity (frame M) a.cal a.prior hρ hα b.pol]
  unfold TrackStairValue.excess Value.target Value.omitted' at he
  linarith only [he,ht,mul_le_mul_of_nonneg_left hw
    (show (0:ℝ) ≤ 2*(J.rate:ℝ) by positivity),hr,Cascade.max_le]

#print axioms ends
end TrackSharpValue
