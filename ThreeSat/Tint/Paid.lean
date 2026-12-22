module
public import SatShade
public meta import SatShade
public import ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
@[expose] public section


namespace ThreeSat.Tint
open ThreeSat.Reference

theorem paid_shade : paid shade (marks atoms) = true := by native_decide

end ThreeSat.Tint

