module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii13
import all TrackGrams.Radii13
public meta import TrackGrams.Radii13
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P13
import all TrackSlope.P13
public meta import TrackSlope.P13
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "13" ThreeSat.Window.band13

namespace TrackHigh.W13
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W13.prices band13.r band13.s) :
    highCheck rearData right.size band13.s band13
      (radii left right (grid band13 input13) band13)
      (maxQ T band13.r band13.s) = true := by
  have hs : band13.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W13.priceWidth) (b:=band13) (r:=rad) (Q:=TrackSlope.W13.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W13.maxQ_cond h) (TrackSlope.W13.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W13
