module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii08
import all TrackGrams.Radii08
public meta import TrackGrams.Radii08
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P08
import all TrackSlope.P08
public meta import TrackSlope.P08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "08" ThreeSat.Window.band08

namespace TrackHigh.W08
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W08.prices band08.r band08.s) :
    highCheck rearData right.size band08.s band08
      (radii left right (grid band08 input08) band08)
      (maxQ T band08.r band08.s) = true := by
  have hs : band08.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W08.priceWidth) (b:=band08) (r:=rad) (Q:=TrackSlope.W08.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W08.maxQ_cond h) (TrackSlope.W08.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W08
