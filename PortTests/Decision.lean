module
public import CertifiedDecision
@[expose] public section

namespace PortTests

def seven := 7
theorem finite : 3 + 4 = seven := by record_decision
theorem conjunction : 3 + 4 = seven ∧ True := ⟨finite, trivial⟩

end PortTests
