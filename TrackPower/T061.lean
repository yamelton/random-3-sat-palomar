module
public import TrackPower.Blocks
import all TrackPower.Blocks
public meta import TrackPower.Blocks
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false
open TrackPower.Make

run_cmd Lean.Elab.Command.liftCoreM do
  build false false
  build false true
  certify false 12

#print axioms TrackPower.Right.ok

