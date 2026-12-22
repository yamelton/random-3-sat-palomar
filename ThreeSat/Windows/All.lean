module
public import ThreeSat.Windows.Certificate
import all ThreeSat.Windows.Certificate
public import ThreeSat.Windows.B00
import all ThreeSat.Windows.B00
public import ThreeSat.Windows.B01
import all ThreeSat.Windows.B01
public import ThreeSat.Windows.B02
import all ThreeSat.Windows.B02
public import ThreeSat.Windows.B03
import all ThreeSat.Windows.B03
public import ThreeSat.Windows.B04
import all ThreeSat.Windows.B04
public import ThreeSat.Windows.B05
import all ThreeSat.Windows.B05
public import ThreeSat.Windows.B06
import all ThreeSat.Windows.B06
public import ThreeSat.Windows.B07
import all ThreeSat.Windows.B07
public import ThreeSat.Windows.B08
import all ThreeSat.Windows.B08
public import ThreeSat.Windows.B09
import all ThreeSat.Windows.B09
public import ThreeSat.Windows.B10
import all ThreeSat.Windows.B10
public import ThreeSat.Windows.B11
import all ThreeSat.Windows.B11
public import ThreeSat.Windows.B12
import all ThreeSat.Windows.B12
public import ThreeSat.Windows.B13
import all ThreeSat.Windows.B13
public import ThreeSat.Windows.B14
import all ThreeSat.Windows.B14
public import ThreeSat.Windows.B15
import all ThreeSat.Windows.B15
public import ThreeSat.Windows.B16
import all ThreeSat.Windows.B16
public import ThreeSat.Windows.B17
import all ThreeSat.Windows.B17
public import ThreeSat.Windows.B18
import all ThreeSat.Windows.B18
public import ThreeSat.Windows.B19
import all ThreeSat.Windows.B19
public import ThreeSat.Windows.B20
import all ThreeSat.Windows.B20
public import ThreeSat.Windows.B21
import all ThreeSat.Windows.B21
public import ThreeSat.Windows.B22
import all ThreeSat.Windows.B22
@[expose] public section


/-! The endpoints of consecutive intervals must agree definitionally.
Both endpoints of every interval are covered. -/
namespace ThreeSat.Window

theorem coverage : Proved 500000 19868512 :=
  join (join (join (join (certified test00)
       (certified test01))
       (join (certified test02)
       (join (certified test03)
       (certified test04))))
       (join (join (certified test05)
       (join (certified test06)
       (certified test07)))
       (join (certified test08)
       (join (certified test09)
       (certified test10)))))
       (join (join (join (certified test11)
       (join (certified test12)
       (certified test13)))
       (join (certified test14)
       (join (certified test15)
       (certified test16))))
       (join (join (certified test17)
       (join (certified test18)
       (certified test19)))
       (join (certified test20)
       (join (certified test21)
       (certified test22)))))

end ThreeSat.Window
