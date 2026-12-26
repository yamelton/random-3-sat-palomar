module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii09
import all TrackGrams.Radii09
public meta import TrackGrams.Radii09
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P09
import all TrackSlope.P09
public meta import TrackSlope.P09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "09" ThreeSat.Window.band09

namespace TrackHigh.W09
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W09.prices band09.r band09.s) :
    highCheck rearData right.size band09.s band09
      (radii left right (grid band09 input09) band09)
      (maxQ T band09.r band09.s) = true := by
  have hs : band09.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W09.priceWidth) (b:=band09) (r:=rad) (Q:=TrackSlope.W09.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W09.maxQ_cond h) (TrackSlope.W09.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W09
