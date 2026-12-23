module
public import Shards.Witness
import all Shards.Witness
public meta import Shards.Witness
public import Joint.StencilExact
import all Joint.StencilExact
public meta import Joint.StencilExact
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.viaDecision 56 "ThreeSat.Stencil.ok._nativeDecide_1_1" `K3Stencil.passed
