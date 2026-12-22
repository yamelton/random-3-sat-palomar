module
public import BypassLow.Reduction
import all BypassLow.Reduction
public import TrackKThree.Uniform
import all TrackKThree.Uniform
@[expose] public section


/-! Individual original decisions are identified by their position in
Random3SAT.checker. Membership is checked against the exact declaration
dependencies after specializing the survey proof. -/
namespace BypassFast
open BypassLow
def route : Reduction.Route := ⟨`BypassFast, [2,5,6,23,26,27,28,29,30,31,32,33,34,35,36,46,47,48,49,50,51,52,53,63,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,120,121,123,124,126,127,128,129], `low021, 9⟩
def rules : Substitution.Rules := TrackKThree.Uniform.rules
end BypassFast
