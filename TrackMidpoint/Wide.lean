module
public import TrackMidpoint.FrontPacked
import all TrackMidpoint.FrontPacked
public meta import TrackMidpoint.FrontPacked
public import TrackMidpoint.FrontChecks
import all TrackMidpoint.FrontChecks
public meta import TrackMidpoint.FrontChecks
public import TrackMidpoint.WideBuild
import all TrackMidpoint.WideBuild
public meta import TrackMidpoint.WideBuild
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM <| Build.makeWide

theorem wide_correct : LowRows.Correct frontData wideFront :=
  LowRows.correct (groups:=frontPackBlocks) front_rep front_size (by decide +kernel) wideFront.ok

#print axioms wideFront.ok
#print axioms wide_correct
end TrackMidpoint
