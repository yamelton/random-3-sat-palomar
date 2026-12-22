module
public import TrackGrams.RowTable
import all TrackGrams.RowTable
public meta import TrackGrams.RowTable
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  for n in [14:19] do TrackGrams.RowTable.orbit.group n
