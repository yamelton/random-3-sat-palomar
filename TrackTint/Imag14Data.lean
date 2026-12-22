module
public import TrackTint.Matrix
import all TrackTint.Matrix
public meta import TrackTint.Matrix
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackTint.Build.propose 14 729 `TrackTint.imag14Words `TrackTint.imag14Fits
  TrackTint.Build.index `TrackTint.imag14Words `TrackTint.imag14At `TrackTint.imag14At_eq 729
