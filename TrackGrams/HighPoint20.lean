module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii20
import all TrackGrams.Radii20
public meta import TrackGrams.Radii20
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P20
import all TrackSlope.P20
public meta import TrackSlope.P20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "20" ThreeSat.Window.band20

namespace TrackHigh.W20
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W20.prices band20.r band20.s) :
    highCheck rearData right.size band20.s band20
      (radii left right (grid band20 input20) band20)
      (maxQ T band20.r band20.s) = true := by
  have hs : band20.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W20.priceWidth) (b:=band20) (r:=rad) (Q:=TrackSlope.W20.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W20.maxQ_cond h) (TrackSlope.W20.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W20
