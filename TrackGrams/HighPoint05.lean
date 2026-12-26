module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii05
import all TrackGrams.Radii05
public meta import TrackGrams.Radii05
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P05
import all TrackSlope.P05
public meta import TrackSlope.P05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "05" ThreeSat.Window.band05

namespace TrackHigh.W05
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W05.prices band05.r band05.s) :
    highCheck rearData right.size band05.s band05
      (radii left right (grid band05 input05) band05)
      (maxQ T band05.r band05.s) = true := by
  have hs : band05.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W05.priceWidth) (b:=band05) (r:=rad) (Q:=TrackSlope.W05.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W05.maxQ_cond h) (TrackSlope.W05.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W05
