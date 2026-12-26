module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii18
import all TrackGrams.Radii18
public meta import TrackGrams.Radii18
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P18
import all TrackSlope.P18
public meta import TrackSlope.P18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "18" ThreeSat.Window.band18

namespace TrackHigh.W18
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W18.prices band18.r band18.s) :
    highCheck rearData right.size band18.s band18
      (radii left right (grid band18 input18) band18)
      (maxQ T band18.r band18.s) = true := by
  have hs : band18.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W18.priceWidth) (b:=band18) (r:=rad) (Q:=TrackSlope.W18.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W18.maxQ_cond h) (TrackSlope.W18.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W18
