module
public import TrackSlope.FactorData
import all TrackSlope.FactorData
public meta import TrackSlope.FactorData
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
open Lean
run_cmd Lean.Elab.Command.liftCoreM do
  TrackTint.Build.prove `TrackSlope.large_ok (mkApp2 (mkConst ``checkFactor)
    (mkConst ``expLarge) (mkConst ``fullLarge)) 833 8
  TrackTint.Build.prove `TrackSlope.small_ok (mkApp2 (mkConst ``checkFactor)
    (mkConst ``expSmall) (mkConst ``fullSmall)) 1024 8
end TrackSlope
