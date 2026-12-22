module
public import TrackGrams.SmallFrame
import all TrackGrams.SmallFrame
public meta import TrackGrams.SmallFrame
public import TrackGrams.PanelRows
import all TrackGrams.PanelRows
public meta import TrackGrams.PanelRows
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| (SmallFrame.plan 3).group (SmallFrame.make 3) 0 1
run_cmd Lean.Elab.Command.liftCoreM <| (SmallFrame.plan 4).group (SmallFrame.make 4) 0 1
