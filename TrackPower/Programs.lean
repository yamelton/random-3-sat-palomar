module
public import TrackPower.Parts
import all TrackPower.Parts
public meta import TrackPower.Parts
public import TrackMidpoint.RearReady
import all TrackMidpoint.RearReady
public meta import TrackMidpoint.RearReady
public import TrackMidpoint.RearPacked
import all TrackMidpoint.RearPacked
public meta import TrackMidpoint.RearPacked
@[expose] public section


namespace TrackPower
open ThreeSat Packet Radar TrackMidpoint Window
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

theorem alignedRear : Window.Aligned 91 rearData 0 rearPacked :=
  Window.aligned rear_rep (of_decide_eq_true passed070)

run_cmd Lean.Elab.Command.liftCoreM <| Window.Gen.blocks true 46 20

#print axioms alignedRear
end TrackPower

