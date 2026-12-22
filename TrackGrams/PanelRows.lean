module
public import TrackGrams.PanelProbe
import all TrackGrams.PanelProbe
public meta import TrackGrams.PanelProbe
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| PanelData.plan.group PanelData.make 0 3
run_cmd Lean.Elab.Command.liftCoreM <| PanelData.plan.group PanelData.make 4 10
run_cmd Lean.Elab.Command.liftCoreM <| PanelData.plan.group PanelData.make 11 20
run_cmd Lean.Elab.Command.liftCoreM <| PanelData.plan.finish 0 20 [3,4,10,11]
#print axioms TrackGrams.PanelRows.valid
