module
public import TrackGrams.RawWeights
import all TrackGrams.RawWeights
public meta import TrackGrams.RawWeights
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM WeightData.certify
run_cmd Lean.Elab.Command.liftCoreM <| WeightData.plan.group WeightData.make 0 1
run_cmd Lean.Elab.Command.liftCoreM <| WeightData.plan.group WeightData.make 95 96

#print axioms TrackGrams.measuredDecay_ok
