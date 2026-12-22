module
public import TrackMidpoint.Rear
import all TrackMidpoint.Rear
public meta import TrackMidpoint.Rear
public import TrackMidpoint.Export
import all TrackMidpoint.Export
public meta import TrackMidpoint.Export
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.exportTable true

theorem rear_rep : Representation 91 rearData rearPacked :=
  Vector.finished rear_eq rear_valid rear_packing

#print axioms rear_packing
#print axioms rear_rep
end TrackMidpoint
