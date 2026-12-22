module
public import CertifiedDecision
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace ThreeSat.Packet

theorem form_left : shape true left = true := by record_decision
theorem form_right : shape false right = true := by record_decision
theorem passed_left : pass true left = true := by record_decision
theorem passed_right : pass false right = true := by record_decision

end ThreeSat.Packet
