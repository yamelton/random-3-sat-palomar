module
public import SPAnalysis.ThreeResidual
import all SPAnalysis.ThreeResidual
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
namespace SPA.ThreeLeft
open SiteQuadrature MomentQuadrature Global
set_option maxRecDepth 10000
attribute [local irreducible] data images residual retained

/-- Negative true trial score including the entire residual correction at
the printed density 4.2667842934. -/
theorem three_left_budget_negative :
    score 3 (by decide) alpha trial+(3*(alpha:ℝ)/(1-98/100))*
      squaredDistance (panelWeight 3 33) (update 3 (by decide) alpha trial) trial<0 := by
  obtain ⟨d,db,dist⟩ := three_checked_residual
  let z := update 3 (by decide) alpha trial
  have ht : row3.left.Contains (alpha:ℝ) := exact_left row3 (by simp [trials]) (by decide)
  have c : (scale row3.left 3).Contains (3*(alpha:ℝ)) := by
    rw [mul_comm]; exact I.contains_scale ht 3
  have den : (rat 2 100).Contains (1-98/100:ℝ) := by
    convert I.contains_rat 2 100 (by decide) using 1 <;> norm_num
  have gain := I.contains_divPos (I.contains_mul c db) den (by decide : 0<(rat 2 100).lo)
  have last : data[32]!.1[0]!.Contains (damping rate warnings 32 0) := by
    simpa using (sample (n:=32) (j:=0) (by decide) (by decide)).1
  have err : (add (overNat data[32]!.1[0]! (33*2^32)) (rat 1 (10^18))).Contains
      (damping rate warnings 32 0/(33*2^32)+1/10^18) := by
    convert I.contains_add (I.contains_overNat last (by decide : 0<33*2^32)) (I.contains_rat 1 (10^18) (by decide)) using 1 <;> norm_num
  have fin := retained_contains row3 (by simp [trials]) (by decide) alpha ht 32 tests.2.1
  have zeroBox : zero.Contains 0 := by simpa [zero] using I.contains_whole 0
  have total := I.real_lt_of_below (I.contains_add (I.contains_add fin err) gain) zeroBox tests.2.2.2
  have hw := finiteInverse_productLaw 2 (by decide) trial (TrialLaw.finite row3 (TrialLaw.valid_printed _ (by simp [trials])))
  have grid := (abs_le.mp (refined_site_error 3 (by decide) alpha trial hw trial_field)).2
  let site := ∫ a,siteCost a.1 a.2 ∂(fields 3 (by decide) alpha trial:Measure Pair)
  let clause := ((row3.k-1:ℕ):ℝ)*(alpha:ℝ)*(∫ p,SurveyPropagation.logCost p ∂(productLaw 3 (by decide) trial:Measure Message))
  change finiteSite rate warnings 32 1024 16-clause+(damping rate warnings 32 0/(33*2^32)+1/10^18)+3*(alpha:ℝ)*d/(1-98/100)<0 at total
  change site-finiteSite rate warnings 32 1024 16≤damping rate warnings 32 0/(33*2^32)+1/10^18 at grid
  change site-clause+3*(alpha:ℝ)/(1-98/100)*squaredDistance (panelWeight 3 33) z trial<0
  have major := mul_le_mul_of_nonneg_left dist (show 0≤3*(alpha:ℝ)/(1-98/100) by positivity)
  apply lt_of_le_of_lt _ total
  apply add_le_add _ (major.trans_eq (by ring))
  linarith only [grid]

end SPA.ThreeLeft
