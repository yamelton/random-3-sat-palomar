module
public import TrackMidpoint.Project
import all TrackMidpoint.Project
public meta import TrackMidpoint.Project
public import TrackMidpoint.Rear
import all TrackMidpoint.Rear
public meta import TrackMidpoint.Rear
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem passed074 : decide (arranged false rearData = true) = true := by
  apply decide_eq_true
  rw [rear_eq]
  exact order_pairs _

run_cmd Lean.Elab.Command.liftCoreM <| Build.project true

theorem rear_size : rearData.size = 11200 := by
  rw [← size_items,rear_items]
  decide +kernel

theorem passed068 : decide (distinct rearData) = true := by
  apply decide_eq_true
  apply distinct_of_items rear_items
  apply unique
  decide +kernel

theorem passed072 : decide (total rearData.size (fun i => (beam rearData i).wt^2) ≤ 2*W^2) = true := by
  apply decide_eq_true
  rw [square_sum,rear_items]
  decide +kernel

#print axioms rear_items
#print axioms rear_size
#print axioms passed068
#print axioms passed072
#print axioms passed074
end TrackMidpoint
