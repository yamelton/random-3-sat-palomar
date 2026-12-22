module
public import CertifiedDecision
public import SatShade
import all SatShade
public meta import SatShade
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
@[expose] public section


namespace ThreeSat.Tint
open ThreeSat.Reference

theorem paid_shade : paid shade (marks atoms) = true := by record_decision

end ThreeSat.Tint

