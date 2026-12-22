module
public import TrackGrams.RawPolys
import all TrackGrams.RawPolys
public meta import TrackGrams.RawPolys
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| PolyData.plan.all PolyData.make 136
#print axioms TrackGrams.Polynomials.valid
