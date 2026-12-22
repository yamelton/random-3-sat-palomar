module
public import TrackSlope.PricePrograms
import all TrackSlope.PricePrograms
public meta import TrackSlope.PricePrograms
public import TrackMidpoint.Inputs
import all TrackMidpoint.Inputs
public meta import TrackMidpoint.Inputs
@[expose] public section


/-! Share each certified interval across all bands with that width. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

open ThreeSat.Window in
run_cmd Lean.Elab.Command.liftCoreM do
  for b in #[band00,band01,band02,band03,band04,band05,band06,band07,
    band08,band09,band10,band11,band12,band13,band14,band15,
    band16,band17,band18,band19,band20,band21,band22] do
    let _ ← TrackSlope.Priced.plan 0 b.s
