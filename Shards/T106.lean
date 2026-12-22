module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import Joint.Shift
import all Joint.Shift
public meta import Joint.Shift
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 106 "ThreeSat.Reference.checked_shift._nativeDecide_1_1" `K3Shift.passed
