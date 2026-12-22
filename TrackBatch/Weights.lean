module
public import TrackMidpoint.WeightTable
import all TrackMidpoint.WeightTable
public meta import TrackMidpoint.WeightTable
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.WeightTable.generate 20 21 0 180
