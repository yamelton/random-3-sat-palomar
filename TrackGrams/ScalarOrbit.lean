module
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
public import TrackGrams.DataPrep
import all TrackGrams.DataPrep
public meta import TrackGrams.DataPrep
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| TrackGrams.Accessibility.prove `TrackGrams.scalarOrbit `TrackGrams.checkedScalarOrbit

#print axioms TrackGrams.checkedScalarOrbit
