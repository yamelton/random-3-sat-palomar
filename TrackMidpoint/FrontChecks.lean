module
public import TrackMidpoint.Project
import all TrackMidpoint.Project
public meta import TrackMidpoint.Project
public import TrackMidpoint.Front
import all TrackMidpoint.Front
public meta import TrackMidpoint.Front
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.project false

theorem front_size : frontData.size = 3400 := by
  rw [← size_items,front_items]
  decide +kernel

theorem passed076 : decide (total frontData.size (fun i => (beam frontData i).wt^2) ≤ 40*W^2) = true := by
  apply decide_eq_true
  rw [square_sum,front_items]
  decide +kernel

theorem passed080 : decide (arranged true frontData = true) = true := by
  apply decide_eq_true
  apply order_of_items front_items
  decide +kernel

theorem passed081 : decide (distinct frontData) = true := by
  apply decide_eq_true
  apply distinct_of_items front_items
  apply unique
  decide +kernel

#print axioms front_items
#print axioms front_size
#print axioms passed076
#print axioms passed080
#print axioms passed081
end TrackMidpoint
