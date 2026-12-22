module
public import TrackMidpoint.Ready
import all TrackMidpoint.Ready
public meta import TrackMidpoint.Ready
public import TrackMidpoint.FrontChecks
import all TrackMidpoint.FrontChecks
public meta import TrackMidpoint.FrontChecks
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Packet

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.checkSafe false

theorem passed078 : decide (ready left.size frontData = true) = true := by
  apply decide_eq_true
  change ready 166 frontData = true
  apply prepared front_eq _ front_valid front_safe
  rw [front_size]
  decide

#print axioms front_safe
#print axioms passed078
end TrackMidpoint
