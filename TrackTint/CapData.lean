module
public import TrackTint.Caps
import all TrackTint.Caps
public meta import TrackTint.Caps
public import TrackTint.RealData
import all TrackTint.RealData
public meta import TrackTint.RealData
public import TrackTint.Imag20Data
import all TrackTint.Imag20Data
public meta import TrackTint.Imag20Data
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackTint

run_cmd Lean.Elab.Command.liftCoreM do
  Build.capData `TrackTint.realWords `TrackTint.imag20Words `TrackTint.t20 `TrackTint.capTable

noncomputable def cap (j k : ℕ) := capValue capTable j k

end TrackTint
