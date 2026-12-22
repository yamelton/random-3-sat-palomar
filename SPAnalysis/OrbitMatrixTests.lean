module
public import CertifiedDecision
public import GlobalAudit.OrbitReference
import all GlobalAudit.OrbitReference
public meta import GlobalAudit.OrbitReference
@[expose] public section


namespace SPA.Global.Reference

/-- Independent coordinatewise enclosure of the six actual packed maps
and of the high-frequency and truncation data used in the orbit run. -/
theorem all_matrices_checked : ∀ j : Fin 7, certified j=true := by record_decision

end SPA.Global.Reference
