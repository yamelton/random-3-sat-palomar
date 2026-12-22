module
public import CertifiedDecision
public import SPAnalysis.ThreeLeftData
import all SPAnalysis.ThreeLeftData
public meta import SPAnalysis.ThreeLeftData
@[expose] public section


namespace SPA.ThreeLeft
open ThreeBox
def radiusBox :=
  add (overNat (scale data[32]!.1[0]! 4) (2^16)) (add (rat 1 (10^10)) (rat (33*1025) tolerance))
theorem radius_nonneg : 0≤radiusBox.lo := by record_decision
end SPA.ThreeLeft
