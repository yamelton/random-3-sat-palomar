module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii12
import all TrackGrams.Radii12
public meta import TrackGrams.Radii12
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P12
import all TrackSlope.P12
public meta import TrackSlope.P12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "12" ThreeSat.Window.band12

namespace TrackHigh.W12
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W12.prices band12.r band12.s) :
    highCheck rearData right.size band12.s band12
      (radii left right (grid band12 input12) band12)
      (maxQ T band12.r band12.s) = true := by
  have hs : band12.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W12.priceWidth) (b:=band12) (r:=rad) (Q:=TrackSlope.W12.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W12.maxQ_cond h) (TrackSlope.W12.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W12
