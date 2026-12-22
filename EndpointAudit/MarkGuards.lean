module
public import CertifiedDecision
public import EndpointAudit.Verify
import all EndpointAudit.Verify
public meta import EndpointAudit.Verify
@[expose] public section


namespace SPA

/-- The range-reduction guard and square-root acceptance used at each
individual product atom of the printed Fourier trials. -/
def markGuard (p : I) : Bool :=
  ok (logCost p) && ok (sqrtI (sub one p)) && decide ((absI (overNat (logCost p) 16)).hi ≤ unit)

def trialGuards (r : Trial) : Bool :=
  let w := products (atoms r) (r.k-1)
  (w.all fun p => markGuard p.1) && ok (expectation (products (atoms r) r.k) logCost)

theorem printed_trial_guards : trials.all trialGuards=true := by record_decision

def meshGuard (j : Nat) : Bool :=
  let u := decayGrid[j]!
  ok (divPos (scale u 4) (mul (rat j 16) (sub one (mul u u)))) &&
  ok (divPos (scale u 4) (add one (mul u u)))

theorem printed_mesh_guards : ok (expNeg (neg (overNat pi 16)))=true ∧
    ((List.range 1024).all fun i => meshGuard (i+1))=true := by record_decision

end SPA
