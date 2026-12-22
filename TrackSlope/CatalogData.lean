module
public import TrackSlope.Catalog
import all TrackSlope.Catalog
public meta import TrackSlope.Catalog
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
run_cmd Lean.Elab.Command.liftCoreM do
  Build.catalog `TrackSlope.catalogRows `TrackSlope.catalogRow

noncomputable def fixed := packed catalogRow
end TrackSlope
