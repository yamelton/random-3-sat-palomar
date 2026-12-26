module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii10
import all TrackGrams.Radii10
public meta import TrackGrams.Radii10
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P10
import all TrackSlope.P10
public meta import TrackSlope.P10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "10" ThreeSat.Window.band10

namespace TrackHigh.W10
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W10.prices band10.r band10.s) :
    highCheck rearData right.size band10.s band10
      (radii left right (grid band10 input10) band10)
      (maxQ T band10.r band10.s) = true := by
  have hs : band10.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W10.priceWidth) (b:=band10) (r:=rad) (Q:=TrackSlope.W10.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W10.maxQ_cond h) (TrackSlope.W10.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W10
