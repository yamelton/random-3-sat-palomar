module
public import CertifiedDecision
public import GlobalAudit
import all GlobalAudit
public meta import GlobalAudit
public import Lean
@[expose] public section


namespace SPA.Global

theorem three_entry_and_invariance : certifiedOrbits 3 40 49 = true := by record_decision
theorem four_entry_and_invariance : certifiedOrbits 4 16 31 = true := by record_decision

theorem three_four_gram_blocks : certifiedBlocks 3 4 = true := by record_decision
theorem four_sixteen_gram_blocks : certifiedBlocks 4 16 = true := by record_decision
theorem five_two_gram_blocks : certifiedBlocks 5 2 = true := by record_decision

theorem common_class_finite_checks : (#[5,6,7].all commonInvariance && uniformInvariance) = true := by record_decision
theorem common_contraction_bases : uniformContraction = true := by record_decision
theorem large_k_finite_score_bounds : largeKBase = true := by record_decision

/-- Exact signed dot products, including non-dyadic coefficients, and
    deliberate failure of both the carry guard and a Schur pivot. -/
private def arithmeticControls : Bool := Id.run do
  let cols := #[#[rat 1 3,whole (-2),whole 5],#[rat (-1) 7,whole 4,zero]]
  let some matrix := buildMap 3 2 (fun j r => cols[j]![r]!) | return false
  let some result := mapPoints matrix #[-2*gridOne,3*gridOne] | return false
  let want := #[rat (-23) 21,whole 16,whole (-10)]
  for r in [:3] do
    let v := toFine result[r]!
    if !(ok v && v.lo≤want[r]!.lo && want[r]!.hi≤v.hi) then return false
  return (mapPoints matrix #[(laneBase:Int),0]).isNone &&
    (leastPivot 2 #[one,whole 2,one] zero).isNone &&
    (leastPivot 2 #[whole 2,one,whole 2] one).isSome

theorem signed_products_and_rejection_controls : arithmeticControls = true := by record_decision

end SPA.Global
