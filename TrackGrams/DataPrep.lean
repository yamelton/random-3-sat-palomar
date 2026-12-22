module
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
public import TrackGrams.Data
import all TrackGrams.Data
public meta import TrackGrams.Data
public import TrackGrams.Accessibility
import all TrackGrams.Accessibility
public meta import TrackGrams.Accessibility
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| TrackGrams.Accessibility.install [`TrackGrams.testSegments,`TrackGrams.scalarOrbit]
