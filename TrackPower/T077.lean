module
public import TrackPower.FrontSmall
import all TrackPower.FrontSmall
public meta import TrackPower.FrontSmall
public import TrackPower.FrontLarge00
import all TrackPower.FrontLarge00
public meta import TrackPower.FrontLarge00
public import TrackPower.FrontLarge01
import all TrackPower.FrontLarge01
public meta import TrackPower.FrontLarge01
public import TrackPower.FrontLarge02
import all TrackPower.FrontLarge02
public meta import TrackPower.FrontLarge02
public import TrackPower.FrontLarge03
import all TrackPower.FrontLarge03
public meta import TrackPower.FrontLarge03
public import TrackPower.FrontLarge04
import all TrackPower.FrontLarge04
public meta import TrackPower.FrontLarge04
public import TrackPower.FrontLarge05
import all TrackPower.FrontLarge05
public meta import TrackPower.FrontLarge05
public import TrackPower.FrontLarge06
import all TrackPower.FrontLarge06
public meta import TrackPower.FrontLarge06
public import TrackPower.FrontLarge07
import all TrackPower.FrontLarge07
public meta import TrackPower.FrontLarge07
public import TrackPower.FrontLarge08
import all TrackPower.FrontLarge08
public meta import TrackPower.FrontLarge08
public import TrackPower.FrontLarge09
import all TrackPower.FrontLarge09
public meta import TrackPower.FrontLarge09
public import TrackPower.FrontLarge10
import all TrackPower.FrontLarge10
public meta import TrackPower.FrontLarge10
public import TrackPower.FrontLarge11
import all TrackPower.FrontLarge11
public meta import TrackPower.FrontLarge11
public import TrackPower.FrontLarge12
import all TrackPower.FrontLarge12
public meta import TrackPower.FrontLarge12
public import TrackPower.FrontLarge13
import all TrackPower.FrontLarge13
public meta import TrackPower.FrontLarge13
public import TrackPower.FrontLarge14
import all TrackPower.FrontLarge14
public meta import TrackPower.FrontLarge14
public import TrackPower.FrontLarge15
import all TrackPower.FrontLarge15
public meta import TrackPower.FrontLarge15
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| connect true 16 424

namespace TrackPower.Front
open ThreeSat Packet Radar TrackMidpoint TrackPower.Signal

theorem basis : Basis true left frontData frontCost := by
  refine ⟨by decide,by decide,by decide +kernel,false,_,frontPacked,front_eq,front_rep,
    of_decide_eq_true passed078,front_cost⟩

theorem passed077 : decide (Radar.run true left frontData = true) = true :=
  Signal.sufficient true left frontData frontCost negative positive rays Both.phases
    basis negative.correct positive.correct rays.correct Both.phases.correct lo mid hi

#print axioms passed077
end TrackPower.Front
