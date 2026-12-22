module
public import TrackGrams.Data
public meta import TrackGrams.Data
public import TrackGrams.Accessibility
public meta import TrackGrams.Accessibility
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| TrackGrams.Accessibility.install [`TrackGrams.testSegments,`TrackGrams.scalarOrbit]
