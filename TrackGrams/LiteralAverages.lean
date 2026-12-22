module
public import TrackGrams.AverageProbe
import all TrackGrams.AverageProbe
public meta import TrackGrams.AverageProbe
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| AverageData.plan.group AverageData.make 8 1624
run_cmd Lean.Elab.Command.liftCoreM <| AverageData.plan.finish 0 1632 [8,1624]

#print axioms TrackGrams.RawAverages.valid
