module
public import TrackGrams.SeedCheck
import all TrackGrams.SeedCheck
public meta import TrackGrams.SeedCheck
public import TrackGrams.GramSeeds
import all TrackGrams.GramSeeds
public meta import TrackGrams.GramSeeds
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| Seed.group 8 9
run_cmd Lean.Elab.Command.liftCoreM <| Seed.group 9 10
run_cmd Lean.Elab.Command.liftCoreM <| Seed.group 10 12
