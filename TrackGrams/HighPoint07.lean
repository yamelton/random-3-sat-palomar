module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii07
import all TrackGrams.Radii07
public meta import TrackGrams.Radii07
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P07
import all TrackSlope.P07
public meta import TrackSlope.P07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "07" ThreeSat.Window.band07

namespace TrackHigh.W07
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W07.prices band07.r band07.s) :
    highCheck rearData right.size band07.s band07
      (radii left right (grid band07 input07) band07)
      (maxQ T band07.r band07.s) = true := by
  have hs : band07.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W07.priceWidth) (b:=band07) (r:=rad) (Q:=TrackSlope.W07.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W07.maxQ_cond h) (TrackSlope.W07.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W07
