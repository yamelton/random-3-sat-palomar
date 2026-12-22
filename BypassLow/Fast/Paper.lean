module
public import BypassLow.Fast.Gap
import all BypassLow.Fast.Gap
@[expose] public section


namespace BypassFast

theorem paper (proof : Evidence) : Random3SAT.Paper :=
  BypassKit.paper (comparison proof) (information_gap proof)

end BypassFast
