module
public import BypassFinite.Verified
import all BypassFinite.Verified
public import BypassLow.Next.Verified
import all BypassLow.Next.Verified
public import BypassPrice.Bound
import all BypassPrice.Bound
public import BypassPrice.Tables
import all BypassPrice.Tables
public import BypassShared.Bounds
import all BypassShared.Bounds
public import Gap.Low
import all Gap.Low
@[expose] public section


/-! The two tangent certificates pay for the additional shared form
up to H = .021, including the first point of the B03 window. -/
open ThreeSat ThreeSat.Tree ThreeSat.Info ThreeSat.Mellin ThreeSat.Reference
open scoped NNReal
noncomputable section

namespace BypassFinite

theorem segment0 : Segment 0 (27/64) :=
  ⟨plan0,fee0,rfl,reach0,paid00,paid01⟩

theorem segment1 : Segment (27/64) 1 :=
  ⟨plan1,fee1,rfl,reach1,paid10,paid11⟩

theorem low_of_accuracy {P : Process} [P.data.Bounds] {a : ℝ} (F : Frame)
    (hg : Good coarse) (ha : Reference.Accurate P.data.μ coarse (22/10^11))
    (hr : 2*(P.rate:ℝ) ≤ (1-1/30000)*Stability.β)
    (hl : 63/10 ≤ (P.rate:ℝ)) (he : (P.rate:ℝ) = 3*a/2)
    {E : Experiment} (hiw : Coordinate.inv E.warning ≤ 142/100)
    (hk : E.hidden ^ 2 ≤ 15*E.cost)
    (hp : E.prior = P.data.ν) (h : E.Calibrated)
    (hle : Coordinate.H E.warning ≤ 21/1000) :
    E.difference P.rate a ≤ -(8/10^6)*Gap.distance E^2 :=
  low021_of_segments price_bound shared_bound hg BypassNext.Prices.verify_prices ha hp h hiw hle
    segment0 segment1 F hr hl he hk

#print axioms segment0
#print axioms segment1
#print axioms low_of_accuracy

open ThreeSat.Link

/-- This specialization inherits the original survey's numerical inputs.
The reduction abstracts the inherited decisions used in this declaration. -/
theorem low021 {E : Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) (hle : Coordinate.H E.warning ≤ 21/1000) :
    E.difference process.rate rSP ≤ -(8/10^6)*Gap.distance E^2 :=
  low_of_accuracy spectrum coarse_good accurate_field Gap.rate_slack rate_bounds.1.le
    rate_eq (Coordinate.inv_cap hp) (Gap.cost_lower hp h) hp h hle

end BypassFinite
