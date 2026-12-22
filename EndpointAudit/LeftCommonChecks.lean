module
public import CertifiedDecision
public import EndpointAudit.MomentQuadrature
import all EndpointAudit.MomentQuadrature
public meta import EndpointAudit.MomentQuadrature
@[expose] public section


namespace SPA.MomentQuadrature

theorem five_tail_ceiling :
    (List.range Global.headSize).all (fun i =>
      Global.boundsFive.upper[i]!.hi*((i+1:Nat):Int) ≤ unit) = true := by record_decision

theorem five_through_ten_left_checks :
    ([row5,row6,row7,row8,row9,row10].all fun r => leftTest r 64)=true := by record_decision

end SPA.MomentQuadrature
