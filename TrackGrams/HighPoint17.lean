module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii17
import all TrackGrams.Radii17
public meta import TrackGrams.Radii17
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P17
import all TrackSlope.P17
public meta import TrackSlope.P17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "17" ThreeSat.Window.band17

namespace TrackHigh.W17
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W17.prices band17.r band17.s) :
    highCheck rearData right.size band17.s band17
      (radii left right (grid band17 input17) band17)
      (maxQ T band17.r band17.s) = true := by
  have hs : band17.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W17.priceWidth) (b:=band17) (r:=rad) (Q:=TrackSlope.W17.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W17.maxQ_cond h) (TrackSlope.W17.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W17
