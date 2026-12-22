module
public import TrackGrams.WeightProbe
import all TrackGrams.WeightProbe
public meta import TrackGrams.WeightProbe
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| WeightData.plan.group WeightData.make 1 95
run_cmd Lean.Elab.Command.liftCoreM <| WeightData.plan.finish 0 96 [1,95]

#print axioms TrackGrams.CellWeights.valid
