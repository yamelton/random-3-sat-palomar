module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii04
import all TrackGrams.Radii04
public meta import TrackGrams.Radii04
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P04
import all TrackSlope.P04
public meta import TrackSlope.P04
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "04" ThreeSat.Window.band04

namespace TrackHigh.W04
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W04.prices band04.r band04.s) :
    highCheck rearData right.size band04.s band04
      (radii left right (grid band04 input04) band04)
      (maxQ T band04.r band04.s) = true := by
  have hs : band04.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W04.priceWidth) (b:=band04) (r:=rad) (Q:=TrackSlope.W04.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W04.maxQ_cond h) (TrackSlope.W04.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W04
