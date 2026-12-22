module
public import TrackPower.Parts
import all TrackPower.Parts
public meta import TrackPower.Parts
public import TrackMidpoint.FrontReady
import all TrackMidpoint.FrontReady
public meta import TrackMidpoint.FrontReady
public import TrackMidpoint.FrontPacked
import all TrackMidpoint.FrontPacked
public meta import TrackMidpoint.FrontPacked
@[expose] public section


namespace TrackPower
open ThreeSat Packet Radar TrackMidpoint Window
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

theorem alignedFront : Window.Aligned 166 frontData 0 frontPacked :=
  Window.aligned front_rep (of_decide_eq_true passed078)

run_cmd Lean.Elab.Command.liftCoreM <| Window.Gen.blocks false 26 20

#print axioms alignedFront
end TrackPower

