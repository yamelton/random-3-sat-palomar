module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii19
import all TrackGrams.Radii19
public meta import TrackGrams.Radii19
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P19
import all TrackSlope.P19
public meta import TrackSlope.P19
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "19" ThreeSat.Window.band19

namespace TrackHigh.W19
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W19.prices band19.r band19.s) :
    highCheck rearData right.size band19.s band19
      (radii left right (grid band19 input19) band19)
      (maxQ T band19.r band19.s) = true := by
  have hs : band19.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W19.priceWidth) (b:=band19) (r:=rad) (Q:=TrackSlope.W19.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W19.maxQ_cond h) (TrackSlope.W19.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W19
