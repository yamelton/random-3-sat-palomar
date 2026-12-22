module
public import EndpointAudit.SiteQuadrature
public meta import EndpointAudit.SiteQuadrature
public import EndpointAudit.ThreeScore
public meta import EndpointAudit.ThreeScore
@[expose] public section


namespace SPA.SiteQuadrature

/-- The 32-mode certificate used by the real-score comparison passes at
the exact rational density 426678429403 / 100000000000. -/
theorem three_sharper_check :
    certifiesPositive row3 ThreeScore.strongerDensity = true := by
  native_decide

end SPA.SiteQuadrature
