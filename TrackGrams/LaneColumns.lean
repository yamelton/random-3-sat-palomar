module
public import TrackGrams.LaneBuild
public meta import TrackGrams.LaneBuild
public import TrackGrams.LiteralAverages
public meta import TrackGrams.LiteralAverages
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM Lane.buildColumns
#print axioms TrackGrams.WideColumns.valid
