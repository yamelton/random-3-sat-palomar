module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import Joint.StencilCost
import all Joint.StencilCost
public meta import Joint.StencilCost
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 57 "ThreeSat.Stencil.budget._nativeDecide_1_1" `K3Stencil.passed_cost
