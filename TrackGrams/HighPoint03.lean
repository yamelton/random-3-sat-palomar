module
public import TrackGrams.WinUpperBuild
import all TrackGrams.WinUpperBuild
public meta import TrackGrams.WinUpperBuild
public import TrackGrams.Radii03
import all TrackGrams.Radii03
public meta import TrackGrams.Radii03
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackSlope.P03
import all TrackSlope.P03
public meta import TrackSlope.P03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.upper "03" ThreeSat.Window.band03

namespace TrackHigh.W03
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window

theorem high_cond {T : Array Linear.Big}
    (h : TrackSlope.MaxQ.Prices T TrackPower.W03.prices band03.r band03.s) :
    highCheck rearData right.size band03.s band03
      (radii left right (grid band03 input03) band03)
      (maxQ T band03.r band03.s) = true := by
  have hs : band03.s ≤ rearData.size := by rw [TrackMidpoint.rear_size]; decide
  exact TrackHigh.checkPrefix (cap:=TrackPower.W03.priceWidth) (b:=band03) (r:=rad) (Q:=TrackSlope.W03.maxQ)
    TrackMidpoint.rear_columns hs (by decide) (by decide) (by decide) (by decide +kernel)
    (TrackSlope.W03.maxQ_cond h) (TrackSlope.W03.bound_cond h)
    rad_eq spread_eq H.ok gram.valid

#print axioms high_cond
end TrackHigh.W03
