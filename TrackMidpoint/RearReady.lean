module
public import TrackMidpoint.Ready
import all TrackMidpoint.Ready
public meta import TrackMidpoint.Ready
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Packet

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.checkSafe true

theorem passed070 : decide (ready right.size rearData = true) = true := by
  apply decide_eq_true
  change ready 91 rearData = true
  apply prepared rear_eq _ rear_valid rear_safe
  rw [rear_size]
  decide

#print axioms rear_safe
#print axioms passed070
end TrackMidpoint
