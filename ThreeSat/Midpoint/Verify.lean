module
public import SatOmit
public meta import SatOmit
public import SatFront
public meta import SatFront
public import SatRear
public meta import SatRear
@[expose] public section


namespace ThreeSat.Midpoint
open Radar

theorem unique_first : distinct frontData := by native_decide
theorem unique_second : distinct rearData := by native_decide
theorem order_first : arranged true frontData = true := by native_decide
theorem order_second : arranged false rearData = true := by native_decide
theorem paid_first : upper true frontData = true := by native_decide
theorem paid_second : upper false rearData = true := by native_decide
theorem budget : total frontData.size (fun i => (beam frontData i).wt^2) ≤ 40*W^2 := by
  native_decide

theorem widest : covers frontData rearData 3400 11200 5000 = true := by native_decide

end ThreeSat.Midpoint
