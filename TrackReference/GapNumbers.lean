module
public import TrackReference.GapFast
import all TrackReference.GapFast
public meta import TrackReference.GapFast
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open TrackReference.FastGap
run_cmd Lean.Elab.Command.liftCoreM <| setup `TrackReference.Gap.source
run_cmd Lean.Elab.Command.liftCoreM <| certify `TrackReference.Gap.source `TrackReference.Gap.output 1
run_cmd Lean.Elab.Command.liftCoreM <| TrackReference.Proposals.oppositeVerify `TrackReference.Gap.control
