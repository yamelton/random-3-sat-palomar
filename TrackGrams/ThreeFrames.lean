module
public import TrackGrams.SmallProbe
import all TrackGrams.SmallProbe
public meta import TrackGrams.SmallProbe
public import TrackGrams.SmallBridge
import all TrackGrams.SmallBridge
public meta import TrackGrams.SmallBridge
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| (SmallFrame.plan 3).group (SmallFrame.make 3) 1 4
run_cmd Lean.Elab.Command.liftCoreM <| (SmallFrame.plan 3).finish 0 4 [1]

namespace TrackGrams
theorem threeFrames_ok : Table.Valid Frame (smallAccept 3 PanelRows.table) 0 4 ThreeFrames.table := by
  rw [←smallBridge]
  exact ThreeFrames.valid

#print axioms threeFrames_ok
end TrackGrams
