module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii16
import all TrackGrams.Radii16
public meta import TrackGrams.Radii16
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P16
import all TrackSlope.P16
public meta import TrackSlope.P16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "16" ThreeSat.Window.band16

namespace TrackHigh.W16
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W16.prices band16.r band16.s) :
    highCheck rearData right.size band16.s band16
      (radii left right (grid band16 input16) band16)
      (maxQ T band16.r band16.s) = true := by
  have hs : band16.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W16.priceWidth) (b:=band16) (r:=rad) (Q:=TrackSlope.W16.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W16.maxQ_cond h) (TrackSlope.W16.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W16
