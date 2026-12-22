module
public import CertifiedDecision
public import EndpointAudit.SiteQuadrature
import all EndpointAudit.SiteQuadrature
public meta import EndpointAudit.SiteQuadrature
@[expose] public section


namespace SPA.SiteQuadrature

theorem positive_printed_right : (trials.all fun r => certifiesPositive r r.right)=true := by
  record_decision

end SPA.SiteQuadrature
