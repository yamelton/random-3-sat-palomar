module
public import TrackMidpoint.OpBuild
import all TrackMidpoint.OpBuild
public meta import TrackMidpoint.OpBuild
public import TrackMidpoint.FrontColumns
import all TrackMidpoint.FrontColumns
public meta import TrackMidpoint.FrontColumns
public import TrackMidpoint.FrontChecks
import all TrackMidpoint.FrontChecks
public meta import TrackMidpoint.FrontChecks
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar TrackBatch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.opBuild false

theorem passed079 : decide (opCheck true Packet.left.size frontData = true) = true :=
  decide_eq_true <| Operator.op true front_columns front_size (by decide)
    frontLower.ok frontTest.valid

#print axioms frontLower.ok
#print axioms frontTest.valid
#print axioms passed079
end TrackMidpoint
