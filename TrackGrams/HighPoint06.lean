module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii06
import all TrackGrams.Radii06
public meta import TrackGrams.Radii06
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P06
import all TrackSlope.P06
public meta import TrackSlope.P06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "06" ThreeSat.Window.band06

namespace TrackHigh.W06
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W06.prices band06.r band06.s) :
    highCheck rearData right.size band06.s band06
      (radii left right (grid band06 input06) band06)
      (maxQ T band06.r band06.s) = true := by
  have hs : band06.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W06.priceWidth) (b:=band06) (r:=rad) (Q:=TrackSlope.W06.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W06.maxQ_cond h) (TrackSlope.W06.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W06
