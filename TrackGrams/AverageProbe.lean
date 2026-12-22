module
public import TrackGrams.RawAverage
public meta import TrackGrams.RawAverage
public import TrackGrams.Polynomials
public meta import TrackGrams.Polynomials
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| AverageData.plan.group AverageData.make 0 8
run_cmd Lean.Elab.Command.liftCoreM <| AverageData.plan.group AverageData.make 1624 1632
