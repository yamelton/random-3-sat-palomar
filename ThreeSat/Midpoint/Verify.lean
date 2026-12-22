module
public import CertifiedDecision
public import SatOmit
import all SatOmit
public meta import SatOmit
public import SatFront
import all SatFront
public meta import SatFront
public import SatRear
import all SatRear
public meta import SatRear
@[expose] public section


namespace ThreeSat.Midpoint
open Radar

theorem unique_first : distinct frontData := by record_decision
theorem unique_second : distinct rearData := by record_decision
theorem order_first : arranged true frontData = true := by record_decision
theorem order_second : arranged false rearData = true := by record_decision
theorem paid_first : upper true frontData = true := by record_decision
theorem paid_second : upper false rearData = true := by record_decision
theorem budget : total frontData.size (fun i => (beam frontData i).wt^2) ≤ 40*W^2 := by
  record_decision

theorem widest : covers frontData rearData 3400 11200 5000 = true := by record_decision

end ThreeSat.Midpoint
