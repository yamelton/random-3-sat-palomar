module
public import TrackMidpoint.Packed
import all TrackMidpoint.Packed
public meta import TrackMidpoint.Packed
public import ThreeSat.Windows.B00
import all ThreeSat.Windows.B00
public meta import ThreeSat.Windows.B00
public import ThreeSat.Windows.B01
import all ThreeSat.Windows.B01
public meta import ThreeSat.Windows.B01
public import ThreeSat.Windows.B02
import all ThreeSat.Windows.B02
public meta import ThreeSat.Windows.B02
public import ThreeSat.Windows.B03
import all ThreeSat.Windows.B03
public meta import ThreeSat.Windows.B03
public import ThreeSat.Windows.B04
import all ThreeSat.Windows.B04
public meta import ThreeSat.Windows.B04
public import ThreeSat.Windows.B05
import all ThreeSat.Windows.B05
public meta import ThreeSat.Windows.B05
public import ThreeSat.Windows.B06
import all ThreeSat.Windows.B06
public meta import ThreeSat.Windows.B06
public import ThreeSat.Windows.B07
import all ThreeSat.Windows.B07
public meta import ThreeSat.Windows.B07
public import ThreeSat.Windows.B08
import all ThreeSat.Windows.B08
public meta import ThreeSat.Windows.B08
public import ThreeSat.Windows.B09
import all ThreeSat.Windows.B09
public meta import ThreeSat.Windows.B09
public import ThreeSat.Windows.B10
import all ThreeSat.Windows.B10
public meta import ThreeSat.Windows.B10
public import ThreeSat.Windows.B11
import all ThreeSat.Windows.B11
public meta import ThreeSat.Windows.B11
public import ThreeSat.Windows.B12
import all ThreeSat.Windows.B12
public meta import ThreeSat.Windows.B12
public import ThreeSat.Windows.B13
import all ThreeSat.Windows.B13
public meta import ThreeSat.Windows.B13
public import ThreeSat.Windows.B14
import all ThreeSat.Windows.B14
public meta import ThreeSat.Windows.B14
public import ThreeSat.Windows.B15
import all ThreeSat.Windows.B15
public meta import ThreeSat.Windows.B15
public import ThreeSat.Windows.B16
import all ThreeSat.Windows.B16
public meta import ThreeSat.Windows.B16
public import ThreeSat.Windows.B17
import all ThreeSat.Windows.B17
public meta import ThreeSat.Windows.B17
public import ThreeSat.Windows.B18
import all ThreeSat.Windows.B18
public meta import ThreeSat.Windows.B18
public import ThreeSat.Windows.B19
import all ThreeSat.Windows.B19
public meta import ThreeSat.Windows.B19
public import ThreeSat.Windows.B20
import all ThreeSat.Windows.B20
public meta import ThreeSat.Windows.B20
public import ThreeSat.Windows.B21
import all ThreeSat.Windows.B21
public meta import ThreeSat.Windows.B21
public import ThreeSat.Windows.B22
import all ThreeSat.Windows.B22
public meta import ThreeSat.Windows.B22
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "00"
#print axioms TrackMidpoint.input00_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "01"
#print axioms TrackMidpoint.input01_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "02"
#print axioms TrackMidpoint.input02_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "03"
#print axioms TrackMidpoint.input03_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "04"
#print axioms TrackMidpoint.input04_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "05"
#print axioms TrackMidpoint.input05_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "06"
#print axioms TrackMidpoint.input06_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "07"
#print axioms TrackMidpoint.input07_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "08"
#print axioms TrackMidpoint.input08_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "09"
#print axioms TrackMidpoint.input09_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "10"
#print axioms TrackMidpoint.input10_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "11"
#print axioms TrackMidpoint.input11_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "12"
#print axioms TrackMidpoint.input12_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "13"
#print axioms TrackMidpoint.input13_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "14"
#print axioms TrackMidpoint.input14_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "15"
#print axioms TrackMidpoint.input15_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "16"
#print axioms TrackMidpoint.input16_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "17"
#print axioms TrackMidpoint.input17_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "18"
#print axioms TrackMidpoint.input18_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "19"
#print axioms TrackMidpoint.input19_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "20"
#print axioms TrackMidpoint.input20_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "21"
#print axioms TrackMidpoint.input21_eq

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Packed.band "22"
#print axioms TrackMidpoint.input22_eq
