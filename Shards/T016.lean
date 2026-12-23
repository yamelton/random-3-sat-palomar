module
public import Shards.Witness
import all Shards.Witness
public meta import Shards.Witness
public import Shards.Entries
import all Shards.Entries
public meta import Shards.Entries
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  for i in [0:80] do K3Entries.prove i
  K3Entries.finish

theorem K3Table.passed :
    decide (∀ t : Fin 5, ∀ j : Fin 256, SPA.Global.Grid.entryOK t j = true) = true :=
  K3Table.sufficient K3Table.checked

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.viaDecision 16 "SPA.Global.Grid.expTable_test._nativeDecide_1_1" `K3Table.passed
