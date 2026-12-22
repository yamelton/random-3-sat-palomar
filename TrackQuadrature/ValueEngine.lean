module
public import TrackQuadrature.ValueReplay
import all TrackQuadrature.ValueReplay
public meta import TrackQuadrature.ValueReplay
@[expose] public section


namespace TrackWindowScore
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.compile
  Compiler.staticRows 0 166

#print axioms TrackWindowScore.fast.ok
#print axioms TrackWindowScore.accepted
end TrackWindowScore
