module
public import TrackPower.RearSmall
import all TrackPower.RearSmall
public meta import TrackPower.RearSmall
public import TrackPower.RearLarge00
import all TrackPower.RearLarge00
public meta import TrackPower.RearLarge00
public import TrackPower.RearLarge01
import all TrackPower.RearLarge01
public meta import TrackPower.RearLarge01
public import TrackPower.RearLarge02
import all TrackPower.RearLarge02
public meta import TrackPower.RearLarge02
public import TrackPower.RearLarge03
import all TrackPower.RearLarge03
public meta import TrackPower.RearLarge03
public import TrackPower.RearLarge04
import all TrackPower.RearLarge04
public meta import TrackPower.RearLarge04
public import TrackPower.RearLarge05
import all TrackPower.RearLarge05
public meta import TrackPower.RearLarge05
public import TrackPower.RearLarge06
import all TrackPower.RearLarge06
public meta import TrackPower.RearLarge06
public import TrackPower.RearLarge07
import all TrackPower.RearLarge07
public meta import TrackPower.RearLarge07
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| connect false 8 398

namespace TrackPower.Rear
open ThreeSat Packet Radar TrackMidpoint TrackPower.Signal

theorem basis : Basis false right rearData rearCost := by
  refine ⟨by decide,by decide,by decide +kernel,true,_,rearPacked,rear_eq,rear_rep,
    of_decide_eq_true passed070,rear_cost⟩

theorem passed071 : decide (Radar.run false right rearData = true) = true :=
  Signal.sufficient false right rearData rearCost negative positive rays Both.phases
    basis negative.correct positive.correct rays.correct Both.phases.correct lo mid hi

#print axioms passed071
end TrackPower.Rear
