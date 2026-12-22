module
public import TrackSlope.Raw
import all TrackSlope.Raw
public meta import TrackSlope.Raw
public import TrackSlope.Tables
import all TrackSlope.Tables
public meta import TrackSlope.Tables
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
open Lean
run_cmd Lean.Elab.Command.liftCoreM do
  Build.gammaData `TrackSlope.gammaRows `TrackSlope.gammaRow

  let k := Raw.input 0
  let z := Raw.N.mk (mkApp (mkConst `TrackSlope.gammaRow) (k/2048).e)
  let v := (z.shr (100*(k%2048))).mask 100
  Raw.specialize `TrackSlope.gamma [(`k,Raw.nt)] Raw.nt v.e
    (mkApp (mkConst ``gammaAt) (mkConst `TrackSlope.gammaRow))
end TrackSlope
