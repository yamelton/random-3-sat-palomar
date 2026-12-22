module
public import CertifiedDecision
public import ThreeSat.Radar.Numbers
import all ThreeSat.Radar.Numbers
public meta import ThreeSat.Radar.Numbers
@[expose] public section


namespace ThreeSat.Radar
open Packet

theorem alpha_sum :
    total left.size (fun i => (read left i).coeff^2) ≤ 2*prec^2 := by record_decision
theorem beta_sum :
    total rearData.size (fun i => (beam rearData i).wt^2) ≤ 2*W^2 := by record_decision

end ThreeSat.Radar
