module
public import TrackGrams.GramRaw
import all TrackGrams.GramRaw
public meta import TrackGrams.GramRaw
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| GramTable.plan.all GramTable.make 6153

#print axioms TrackGrams.GramData.valid

