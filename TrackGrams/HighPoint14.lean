module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii14
import all TrackGrams.Radii14
public meta import TrackGrams.Radii14
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P14
import all TrackSlope.P14
public meta import TrackSlope.P14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "14" ThreeSat.Window.band14

namespace TrackHigh.W14
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W14.prices band14.r band14.s) :
    highCheck rearData right.size band14.s band14
      (radii left right (grid band14 input14) band14)
      (maxQ T band14.r band14.s) = true := by
  have hs : band14.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W14.priceWidth) (b:=band14) (r:=rad) (Q:=TrackSlope.W14.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W14.maxQ_cond h) (TrackSlope.W14.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W14
