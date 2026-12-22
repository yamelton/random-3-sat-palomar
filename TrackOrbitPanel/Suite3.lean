module
public import TrackOrbitPanel.Orbit3_00
import all TrackOrbitPanel.Orbit3_00
public meta import TrackOrbitPanel.Orbit3_00
public import TrackOrbitPanel.Orbit3_01
import all TrackOrbitPanel.Orbit3_01
public meta import TrackOrbitPanel.Orbit3_01
public import TrackOrbitPanel.Orbit3_02
import all TrackOrbitPanel.Orbit3_02
public meta import TrackOrbitPanel.Orbit3_02
public import TrackOrbitPanel.Orbit3_03
import all TrackOrbitPanel.Orbit3_03
public meta import TrackOrbitPanel.Orbit3_03
public import TrackOrbitPanel.Orbit3_04
import all TrackOrbitPanel.Orbit3_04
public meta import TrackOrbitPanel.Orbit3_04
public import TrackOrbitPanel.Orbit3_05
import all TrackOrbitPanel.Orbit3_05
public meta import TrackOrbitPanel.Orbit3_05
public import TrackOrbitPanel.Orbit3_06
import all TrackOrbitPanel.Orbit3_06
public meta import TrackOrbitPanel.Orbit3_06
public import TrackOrbitPanel.Orbit3_07
import all TrackOrbitPanel.Orbit3_07
public meta import TrackOrbitPanel.Orbit3_07
public import TrackOrbitPanel.Orbit3_08
import all TrackOrbitPanel.Orbit3_08
public meta import TrackOrbitPanel.Orbit3_08
public import TrackOrbitPanel.Orbit3_09
import all TrackOrbitPanel.Orbit3_09
public meta import TrackOrbitPanel.Orbit3_09
public import TrackOrbitPanel.Orbit3_10
import all TrackOrbitPanel.Orbit3_10
public meta import TrackOrbitPanel.Orbit3_10
public import TrackOrbitPanel.Orbit3_11
import all TrackOrbitPanel.Orbit3_11
public meta import TrackOrbitPanel.Orbit3_11
public import TrackOrbitPanel.Orbit3_12
import all TrackOrbitPanel.Orbit3_12
public meta import TrackOrbitPanel.Orbit3_12
public import TrackOrbitPanel.Orbit3_13
import all TrackOrbitPanel.Orbit3_13
public meta import TrackOrbitPanel.Orbit3_13
public import TrackOrbitPanel.Orbit3_14
import all TrackOrbitPanel.Orbit3_14
public meta import TrackOrbitPanel.Orbit3_14
public import TrackOrbitPanel.Orbit3_15
import all TrackOrbitPanel.Orbit3_15
public meta import TrackOrbitPanel.Orbit3_15
public import TrackOrbitPanel.Orbit3_16
import all TrackOrbitPanel.Orbit3_16
public meta import TrackOrbitPanel.Orbit3_16
public import TrackOrbitPanel.Orbit3_17
import all TrackOrbitPanel.Orbit3_17
public meta import TrackOrbitPanel.Orbit3_17
public import TrackOrbitPanel.Orbit3_18
import all TrackOrbitPanel.Orbit3_18
public meta import TrackOrbitPanel.Orbit3_18
public import TrackOrbitPanel.Orbit3_19
import all TrackOrbitPanel.Orbit3_19
public meta import TrackOrbitPanel.Orbit3_19
public import TrackOrbitPanel.Orbit3_20
import all TrackOrbitPanel.Orbit3_20
public meta import TrackOrbitPanel.Orbit3_20
public import TrackOrbitPanel.Orbit3_21
import all TrackOrbitPanel.Orbit3_21
public meta import TrackOrbitPanel.Orbit3_21
public import TrackOrbitPanel.Orbit3_22
import all TrackOrbitPanel.Orbit3_22
public meta import TrackOrbitPanel.Orbit3_22
public import TrackOrbitPanel.Orbit3_23
import all TrackOrbitPanel.Orbit3_23
public meta import TrackOrbitPanel.Orbit3_23
public import TrackOrbitPanel.Orbit3_24
import all TrackOrbitPanel.Orbit3_24
public meta import TrackOrbitPanel.Orbit3_24
public import TrackOrbitPanel.Orbit3_25
import all TrackOrbitPanel.Orbit3_25
public meta import TrackOrbitPanel.Orbit3_25
public import TrackOrbitPanel.Orbit3_26
import all TrackOrbitPanel.Orbit3_26
public meta import TrackOrbitPanel.Orbit3_26
public import TrackOrbitPanel.Orbit3_27
import all TrackOrbitPanel.Orbit3_27
public meta import TrackOrbitPanel.Orbit3_27
public import TrackOrbitPanel.Orbit3_28
import all TrackOrbitPanel.Orbit3_28
public meta import TrackOrbitPanel.Orbit3_28
public import TrackOrbitPanel.Orbit3_29
import all TrackOrbitPanel.Orbit3_29
public meta import TrackOrbitPanel.Orbit3_29
public import TrackOrbitPanel.Orbit3_30
import all TrackOrbitPanel.Orbit3_30
public meta import TrackOrbitPanel.Orbit3_30
public import TrackOrbitPanel.Orbit3_31
import all TrackOrbitPanel.Orbit3_31
public meta import TrackOrbitPanel.Orbit3_31
public import TrackOrbitPanel.Orbit3_32
import all TrackOrbitPanel.Orbit3_32
public meta import TrackOrbitPanel.Orbit3_32
public import TrackOrbitPanel.Orbit3_33
import all TrackOrbitPanel.Orbit3_33
public meta import TrackOrbitPanel.Orbit3_33
public import TrackOrbitPanel.Orbit3_34
import all TrackOrbitPanel.Orbit3_34
public meta import TrackOrbitPanel.Orbit3_34
public import TrackOrbitPanel.Orbit3_35
import all TrackOrbitPanel.Orbit3_35
public meta import TrackOrbitPanel.Orbit3_35
public import TrackOrbitPanel.Orbit3_36
import all TrackOrbitPanel.Orbit3_36
public meta import TrackOrbitPanel.Orbit3_36
public import TrackOrbitPanel.Orbit3_37
import all TrackOrbitPanel.Orbit3_37
public meta import TrackOrbitPanel.Orbit3_37
public import TrackOrbitPanel.Orbit3_38
import all TrackOrbitPanel.Orbit3_38
public meta import TrackOrbitPanel.Orbit3_38
public import TrackOrbitPanel.Orbit3_39
import all TrackOrbitPanel.Orbit3_39
public meta import TrackOrbitPanel.Orbit3_39
public import TrackOrbitPanel.CellCheck
import all TrackOrbitPanel.CellCheck
public meta import TrackOrbitPanel.CellCheck
public import TrackPanels.Seeds
import all TrackPanels.Seeds
public meta import TrackPanels.Seeds
@[expose] public section


namespace TrackPanels
open OrbitPanel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| OrbitPanel.proveSuite 3 40 `TrackPanels.trajectory3

theorem passed024 :
    decide (SPA.Global.certifiedOrbits 3 40 49 = true) = true :=
  decide_eq_true (Suite.certifies model_exact v3 cells3_exact depth3 trajectory3)

#print axioms passed024
end TrackPanels
