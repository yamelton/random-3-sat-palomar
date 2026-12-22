module
public import TrackSlope.FactorData
import all TrackSlope.FactorData
public meta import TrackSlope.FactorData
public import TrackSlope.GammaData
import all TrackSlope.GammaData
public meta import TrackSlope.GammaData
public import TrackSlope.CatalogData
import all TrackSlope.CatalogData
public meta import TrackSlope.CatalogData
public import TrackSlope.Program
import all TrackSlope.Program
public meta import TrackSlope.Program
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Raw.program `TrackSlope.compute `TrackSlope.exp `TrackSlope.gamma
