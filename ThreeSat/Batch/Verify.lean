module
public import CertifiedDecision
public import SatSchur
import all SatSchur
public meta import SatSchur
public import ThreeSat.Curvature.Check
import all ThreeSat.Curvature.Check
public meta import ThreeSat.Curvature.Check
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
@[expose] public section


/-! Exact integer certificate for the sufficient matrix inequality.
The verification can be performed before any of the interpretation
lemmas are elaborated. -/
namespace ThreeSat.Batch

def positions := Curvature.support.toArray
def sizes := positions.map fun p => (Curvature.U p.1 p.2 : ℤ)
def tests := verify (Reference.marks Reference.atoms) positions sizes

set_option maxHeartbeats 0 in
theorem certified : tests = true := by record_decision

end ThreeSat.Batch
