module
public import TrackGrams.LiteralGramA
import all TrackGrams.LiteralGramA
public meta import TrackGrams.LiteralGramA
public import TrackGrams.LiteralGramB
import all TrackGrams.LiteralGramB
public meta import TrackGrams.LiteralGramB
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| GramCells.plan.finish 8 16 [9,10,12]
#print axioms TrackGrams.GramValues.valid
