module
public import Shards.Scalar
import all Shards.Scalar
public meta import Shards.Scalar
public import Joint.Mesh
import all Joint.Mesh
public meta import Joint.Mesh
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.scalar `K3Mesh.seed `K3Mesh.checked

theorem K3Mesh.passed :
    decide (SPA.ok (SPA.expNeg (SPA.neg (SPA.overNat SPA.pi 16))) = true ∧
      ((List.range 1024).all fun i => SPA.meshGuard (i+1)) = true) = true :=
  K3Mesh.sufficient K3Mesh.checked

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 10 "SPA.printed_mesh_guards._nativeDecide_1_1" `K3Mesh.passed
