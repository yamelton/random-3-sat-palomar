module
public import SPAnalysis.FourResidual
import all SPAnalysis.FourResidual
public import SPAnalysis.FiveZero
import all SPAnalysis.FiveZero
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.MomentQuadrature
open Global SiteQuadrature
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] retained fourResidual momentRow updated qBound

/-- The true trial score plus the full infinite residual budget is negative
at the printed four-SAT left endpoint. -/
theorem four_left_budget_negative :
    let α := (bracket 4).1.toNNReal
    let x := printedLaw row4 (by simp [trials])
    score 4 (by decide) α x + (6*(α:ℝ)/(1-99/100))*
      squaredDistance (panelWeight 4 6) (update 4 (by decide) α x) x < 0 := by
  let r := row4
  have hr : r∈trials := by simp [r,trials]
  let α := (bracket 4).1.toNNReal
  let ρ := countRate 4 α
  let w := printedWarnings r hr (by decide)
  let x := printedLaw r hr
  let z := update 4 (by decide) α x
  let rate := overNat (scale r.left 4) 2
  let rows := allRows r r.left headSize
  let y := updated rows headSize
  let q := qBound 4
  let s := retained r r.left 24
  let se := add (overNat rows[24]!.atZero (2^24*25)) (rat 1 (10^18))
  let gain := divPos (mul (scale r.left 6) (fourResidual y)) (sub one q)
  have tests : (((rows.all (·.valid) && decide (0≤(radius rows).lo)) && s.2) &&
    atMost (fieldCap (trialProducts r 3) rate) (rat 8 5) && below q one && below (add (add s.1 se) gain) zero)=true := by
    dsimp only [gain,se,y,rows,allRows]; exact four_left_test
  obtain ⟨h4,total⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨h3,qOK⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨h2,fc⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨h1,sc⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨rc,rad⟩ := Bool.and_eq_true_iff.mp h1
  have ht : r.left.Contains (α:ℝ) := exact_left r hr (by decide)
  have rt : rate.Contains (ρ:ℝ) := by
    simpa [ρ,countRate,rate,mul_comm] using I.contains_overNat (I.contains_scale ht 4) (by decide : 0<2)
  have field := real_field_bound r hr (by decide) rt fc
  have image := printed_updated_moments r hr (by decide) α ht headSize (by decide) rc field (of_decide_eq_true rad)
  obtain ⟨d,db,dist⟩ := four_checked_residual z y image
  have last := zero_column r hr (by decide) r.left headSize 24 (by decide) ρ rt rc
  have sebox := site_allowance last
  have c : (scale r.left 6).Contains (6*(α:ℝ)) := by
    simpa [mul_comm] using I.contains_scale ht 6
  have qo : q.Contains (99/100:ℝ) := by
    unfold q qBound; exact I.contains_rat 99 100 (by decide)
  have oo : one.Contains 1 := by simpa [one] using I.contains_whole 1
  have gb := I.contains_divPos (I.contains_mul c db) (I.contains_sub oo qo) (positive_den qOK)
  have fin := retained_contains r hr (by decide) α ht 24 sc
  have zz : zero.Contains 0 := by simpa [zero] using I.contains_whole 0
  have h := I.real_lt_of_below (I.contains_add (I.contains_add fin sebox) gb) zz total
  have hw := finiteInverse_productLaw (r.k-1) (by decide) x (TrialLaw.finite r (TrialLaw.valid_printed r hr))
  have upper := (abs_le.mp (printed_site_error r.k (by decide) α x hw field)).2
  let clause := ((r.k-1:ℕ):ℝ)*(α:ℝ)*(∫ p,SurveyPropagation.logCost p ∂(productLaw r.k (by decide) x:Measure Message))
  let site := ∫ a,siteCost a.1 a.2 ∂(fields 4 (by decide) α x:Measure Pair)
  change finiteSite ρ w 24 1024 16-clause+(damping ρ w 24 0/(2^24*25)+1/10^18)+6*(α:ℝ)*d/(1-99/100)<0 at h
  change site-finiteSite ρ w 24 1024 16≤damping ρ w 24 0/(2^24*25)+1/10^18 at upper
  change site-clause+6*(α:ℝ)/(1-99/100)*squaredDistance (panelWeight 4 6) z x<0
  have major := mul_le_mul_of_nonneg_left dist (show 0≤6*(α:ℝ)/(1-99/100) by positivity)
  change 6*(α:ℝ)/(1-99/100)*squaredDistance (panelWeight 4 6) z x≤6*(α:ℝ)/(1-99/100)*d at major
  apply lt_of_le_of_lt _ h
  apply add_le_add _ (major.trans_eq (by ring))
  linarith only [upper]

end SPA.MomentQuadrature
