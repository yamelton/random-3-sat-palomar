module
public import Shards.Prepare
import all Shards.Prepare
public meta import Shards.Prepare
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.prove 116 "ThreeSat.Link.trial_upper._nativeDecide_1_1" false

