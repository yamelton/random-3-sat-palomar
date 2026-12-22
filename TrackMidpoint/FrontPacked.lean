module
public import TrackMidpoint.Front
import all TrackMidpoint.Front
public meta import TrackMidpoint.Front
public import TrackMidpoint.Export
import all TrackMidpoint.Export
public meta import TrackMidpoint.Export
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.exportTable false

theorem front_rep : Representation 166 frontData frontPacked :=
  Vector.finished front_eq front_valid front_packing

#print axioms front_packing
#print axioms front_rep
end TrackMidpoint
