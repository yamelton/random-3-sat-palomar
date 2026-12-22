module
public import SatProfile
public meta import SatProfile
public import ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
@[expose] public section


/-! The seven inequalities on the finite rule. -/

namespace ThreeSat.Profile
open ThreeSat.Reference

theorem verify_prices : verify den coarse := by native_decide

end ThreeSat.Profile
