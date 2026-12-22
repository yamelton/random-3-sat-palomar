module
public import TrackSlope.ProductProgram
import all TrackSlope.ProductProgram
public meta import TrackSlope.ProductProgram
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
run_cmd Lean.Elab.Command.liftCoreM do
  Build.saveFactors expLarge 833 128 `TrackSlope.fullLarge `TrackSlope.compactLarge
  Build.saveFactors expSmall 1024 92 `TrackSlope.fullSmall `TrackSlope.compactSmall

  Raw.expProgram `TrackSlope.exp `TrackSlope.compactLarge `TrackSlope.compactSmall
end TrackSlope
