module
public import TrackPower.Programs
import all TrackPower.Programs
public meta import TrackPower.Programs
public import TrackMidpoint.Inputs
import all TrackMidpoint.Inputs
public meta import TrackMidpoint.Inputs
@[expose] public section


/-! Share one instance of each interval with all bands that need it. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

open ThreeSat.Window in
run_cmd Lean.Elab.Command.liftCoreM do
  for b in #[band00,band01,band02,band03,band04,band05,band06,band07,
    band08,band09,band10,band11,band12,band13,band14,band15,
    band16,band17,band18,band19,band20,band21,band22] do
    let _ ← TrackPower.Window.Gen.plan 0 b.s
