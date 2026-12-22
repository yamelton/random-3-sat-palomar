module
public import TrackSlope.RoofTable
import all TrackSlope.RoofTable
public meta import TrackSlope.RoofTable
public import TrackMidpoint.Inputs
import all TrackMidpoint.Inputs
public meta import TrackMidpoint.Inputs
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

open ThreeSat.Window in
run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Build.roofs #[band00.gas,band01.gas,band02.gas,band03.gas,band04.gas,
    band05.gas,band06.gas,band07.gas,band08.gas,band09.gas,band10.gas,band11.gas,
    band12.gas,band13.gas,band14.gas,band15.gas,band16.gas,band17.gas,band18.gas,
    band19.gas,band20.gas,band21.gas,band22.gas]

#print axioms TrackSlope.roof00_ok
#print axioms TrackSlope.roof22_ok
