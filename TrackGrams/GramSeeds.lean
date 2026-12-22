module
public import TrackGrams.RawSeed
import all TrackGrams.RawSeed
public meta import TrackGrams.RawSeed
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| Seed.plan.group Seed.make 0 18
run_cmd Lean.Elab.Command.liftCoreM <| Seed.plan.group Seed.make 18 144
run_cmd Lean.Elab.Command.liftCoreM <| Seed.plan.finish 0 144 [18]
#print axioms TrackGrams.Seeds.valid
