module
public import TrackPower.Plans
import all TrackPower.Plans
public meta import TrackPower.Plans
public import TrackPower.Locations
import all TrackPower.Locations
public meta import TrackPower.Locations
public import TrackPower.Check
import all TrackPower.Check
public meta import TrackPower.Check
public import TrackPower.Point09
import all TrackPower.Point09
public meta import TrackPower.Point09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackPower.Window.Gen.checkBand "09" ThreeSat.Window.band09

#print axioms TrackPower.W09.prepared
