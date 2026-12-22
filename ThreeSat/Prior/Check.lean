module
public import CertifiedDecision
public import SatPrior
import all SatPrior
public meta import SatPrior
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
public import ThreeSat.Reference.Tensor
import all ThreeSat.Reference.Tensor
public meta import ThreeSat.Reference.Tensor
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace ThreeSat.Prior
open ThreeSat.Packet ThreeSat.Reference

def initial := table (singles atoms) left right

theorem ok : coarse initial left right = true := by record_decision

end ThreeSat.Prior
