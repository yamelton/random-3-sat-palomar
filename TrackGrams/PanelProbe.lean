module
public import TrackGrams.Panel
import all TrackGrams.Panel
public meta import TrackGrams.Panel
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| PanelData.plan.group PanelData.make 3 4
run_cmd Lean.Elab.Command.liftCoreM <| PanelData.plan.group PanelData.make 10 11
