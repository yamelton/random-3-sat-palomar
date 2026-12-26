module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii15
import all TrackGrams.Radii15
public meta import TrackGrams.Radii15
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P15
import all TrackSlope.P15
public meta import TrackSlope.P15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "15" ThreeSat.Window.band15

namespace TrackHigh.W15
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W15.prices band15.r band15.s) :
    highCheck rearData right.size band15.s band15
      (radii left right (grid band15 input15) band15)
      (maxQ T band15.r band15.s) = true := by
  have hs : band15.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W15.priceWidth) (b:=band15) (r:=rad) (Q:=TrackSlope.W15.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W15.maxQ_cond h) (TrackSlope.W15.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W15
