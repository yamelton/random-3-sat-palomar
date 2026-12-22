module
public import TrackGrams.ThreeSlices
import all TrackGrams.ThreeSlices
public meta import TrackGrams.ThreeSlices
public import TrackGrams.LiteralWeights
import all TrackGrams.LiteralWeights
public meta import TrackGrams.LiteralWeights
public import TrackGrams.Build
import all TrackGrams.Build
public meta import TrackGrams.Build
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM Build.three.packAll
#print axioms TrackGrams.ThreePacks.valid
