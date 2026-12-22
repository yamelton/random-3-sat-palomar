module
public import TrackMidpoint.OpBuild
import all TrackMidpoint.OpBuild
public meta import TrackMidpoint.OpBuild
public import TrackMidpoint.RearColumns
import all TrackMidpoint.RearColumns
public meta import TrackMidpoint.RearColumns
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar TrackBatch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.opBuild true

theorem passed069 : decide (opCheck false Packet.right.size rearData = true) = true :=
  decide_eq_true <| Operator.op false rear_columns rear_size (by decide)
    rearLower.ok rearTest.valid

#print axioms rearLower.ok
#print axioms rearTest.valid
#print axioms passed069
end TrackMidpoint
