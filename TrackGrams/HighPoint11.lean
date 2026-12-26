module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii11
import all TrackGrams.Radii11
public meta import TrackGrams.Radii11
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P11
import all TrackSlope.P11
public meta import TrackSlope.P11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "11" ThreeSat.Window.band11

namespace TrackHigh.W11
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W11.prices band11.r band11.s) :
    highCheck rearData right.size band11.s band11
      (radii left right (grid band11 input11) band11)
      (maxQ T band11.r band11.s) = true := by
  have hs : band11.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W11.priceWidth) (b:=band11) (r:=rad) (Q:=TrackSlope.W11.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W11.maxQ_cond h) (TrackSlope.W11.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W11
