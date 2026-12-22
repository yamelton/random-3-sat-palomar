module
public import TrackGrams.SmallFrame
import all TrackGrams.SmallFrame
public meta import TrackGrams.SmallFrame
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| Accessibility.bridge `TrackGrams.smallAccept `TrackGrams.smallBridge

#print axioms TrackGrams.smallBridge
