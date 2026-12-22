module
public import SPAnalysis.PrintedMomentRows
import all SPAnalysis.PrintedMomentRows
public import SPAnalysis.CheckedResidual
import all SPAnalysis.CheckedResidual
public import SPAnalysis.RightTrialScores
import all SPAnalysis.RightTrialScores
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.MomentQuadrature
open SiteQuadrature
set_option maxRecDepth 10000
attribute [local irreducible] retained momentRow updated residual qBound

private theorem one_repr : one.Contains 1 := by simpa [one] using I.contains_whole 1

theorem real_field_bound (r : Trial) (hr : r∈trials) (hk : 2<r.k) {rate : I} {ρ : ℝ≥0}
    (rt : rate.Contains (ρ:ℝ)) (f : atMost (fieldCap (trialProducts r (r.k-1)) rate) (rat 8 5)=true) :
    (ρ:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(printedWarnings r hr (by omega):Measure Message))≤8/5 := by
  obtain ⟨good,ends⟩ := Bool.and_eq_true_iff.mp f
  have c := contains_trial_field_cap r (TrialLaw.valid_printed r hr) (r.k-1) (by omega) rt (Bool.and_eq_true_iff.mp good).1
  have rhs : (rat 8 5).Contains (8/5:ℝ) := by simpa using I.contains_rat 8 5 (by decide)
  have ord : (fieldCap (trialProducts r (r.k-1)) rate).hi≤(rat 8 5).lo := of_decide_eq_true ends
  exact c.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast ord) I.unit_pos.le).trans rhs.1)

theorem positive_den {q : I} (good : below q one=true) : 0<(sub one q).lo := by
  obtain ⟨both,lt⟩ := Bool.and_eq_true_iff.mp good
  have qgood := (Bool.and_eq_true_iff.mp both).1
  have cmp : q.hi < one.lo := of_decide_eq_true lt
  have ng : ok (neg q)=true := by simpa [ok,neg] using qgood
  simp only [sub,add,ng,show ok one=true by decide,Bool.and_self,if_true]
  change 0<one.lo + -q.hi; omega

private theorem mesh_tolerance : (rat 1 (10^18)).Contains (1/10^18:ℝ) := by
  convert I.contains_rat 1 (1000000000000000000:ℤ) (by decide) using 2 <;> norm_num

theorem site_allowance {v : I} {f : ℝ} (hv : v.Contains f) :
    (add (overNat v (2^24*25)) (rat 1 (10^18))).Contains (f/(2^24*25)+1/10^18) := by
  have eqn : ((2^24*25:ℕ):ℝ)=2^24*25 := by norm_num
  simpa only [eqn] using I.contains_add (I.contains_overNat hv (by decide : 0<2^24*25)) mesh_tolerance

private theorem choose_scale {t : I} {v : ℝ} (ht : t.Contains v) (k : ℕ) (hk : 1≤k) :
    (scale t (choose k 2)).Contains ((k:ℝ)*((k-1:ℕ):ℝ)/2*v) := by
  have val : (k:ℝ)*((k-1:ℕ):ℝ)/2*v=v*((choose k 2:ℕ):ℝ) := by
    rw [choose_correct,Nat.cast_choose_two,Nat.cast_sub hk,Nat.cast_one]; ring
  rw [val]; exact I.contains_scale ht _

set_option maxHeartbeats 1000000 in
theorem negative_of_certificate (r : Trial) (hr : r∈trials) (low : 5≤r.k) (high : r.k≤10)
    {a : ℝ} (ha : a∈domain r.k) (ht : r.left.Contains (a.toNNReal:ℝ))
    {η : ℝ → SurveyPropagation.Law} (sel : isSelection r.k (by omega) η) {R : ℕ}
    (pass : leftTest r R=true) : selectedScore r.k (by omega) η a < 0 := by
  let α := a.toNNReal
  let ρ := countRate r.k α
  let w := printedWarnings r hr (by omega)
  let x := printedLaw r hr
  let z := update r.k (by omega) α x
  let rate := overNat (scale r.left r.k) 2
  let xs := trialProducts r (r.k-1)
  let rows := allRows r r.left R
  let y := updated rows R
  let q := qBound r.k
  let s := retained r r.left 24
  let se := add (overNat rows[24]!.atZero ((2^24)*25)) (rat 1 (10^18))
  let gain := divPos (mul (scale r.left (choose r.k 2)) (residual r y R)) (sub one q)
  have tests : ((((decide (0<R) && decide (R≤256)) && rows.all (·.valid)) &&
    decide (0≤(radius rows).lo)) && s.2 && atMost (fieldCap xs rate) (rat 8 5) && below q one &&
    below (add (add s.1 se) gain) zero)=true := by
    exact pass
  obtain ⟨h6,total⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨h5,qOK⟩ := Bool.and_eq_true_iff.mp h6
  obtain ⟨h4,fieldOK⟩ := Bool.and_eq_true_iff.mp h5
  obtain ⟨h3,siteOK⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨h2,rad⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨h1,rowOK⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨rp',small'⟩ := Bool.and_eq_true_iff.mp h1
  have radiusOK := of_decide_eq_true rad
  have rp := of_decide_eq_true rp'
  have small := of_decide_eq_true small'
  have rt : rate.Contains (ρ:ℝ) := by
    simpa [ρ,countRate,rate,α,mul_comm] using I.contains_overNat (I.contains_scale ht r.k) (by decide : 0<2)
  have field := real_field_bound r hr (by omega) rt fieldOK
  have image : ∀ j<R,y[j]!.Contains (SurveyPropagation.moment z (j+1)) :=
    printed_updated_moments r hr (by omega) α ht R small rowOK field radiusOK
  obtain ⟨d,db,dist⟩ := checked_residual r hr low z y rp image
  have qbox := printed_factor low high
  have qb : residualFactor r.k < 1 := I.real_lt_of_below qbox one_repr qOK
  have cb : (scale r.left (choose r.k 2)).Contains
      ((r.k:ℝ)*((r.k-1:ℕ):ℝ)/2*(α:ℝ)) := choose_scale ht r.k (by omega)
  have gbox := I.contains_divPos (I.contains_mul cb db) (I.contains_sub one_repr qbox) (positive_den qOK)
  let A := (r.k:ℝ)*((r.k-1:ℕ):ℝ)/2*(α:ℝ)
  have gap := selected_gap_from_residual low ha sel (TrialLaw.printed_common_mem r hr low)
  have maxGap : selectedScore r.k (by omega) η a-score r.k (by omega) α x ≤ A*d/(1-residualFactor r.k) := by
    have pos : 0≤A/(1-residualFactor r.k) := div_nonneg (by dsimp [A]; positivity) (sub_nonneg.mpr qb.le)
    exact gap.trans ((mul_le_mul_of_nonneg_left dist pos).trans_eq (by ring))
  have last : rows[24]!.atZero.Contains (damping ρ w 24 0) :=
    zero_column r hr (by omega) r.left R 24 (by decide) ρ rt rowOK
  have sebox : se.Contains (damping ρ w 24 0/(2^24*25)+1/10^18) := site_allowance last
  have finite := retained_contains r hr (by omega) α ht 24 siteOK
  have zeroBox : zero.Contains 0 := by simpa [zero] using I.contains_whole 0
  have neg := I.real_lt_of_below (I.contains_add (I.contains_add finite sebox) gbox) zeroBox total
  have hw := finiteInverse_productLaw (r.k-1) (by omega) x (TrialLaw.finite r (TrialLaw.valid_printed r hr))
  have bound := (abs_le.mp (printed_site_error r.k (by omega) α x hw field)).2
  let clause := ((r.k-1:ℕ):ℝ)*(α:ℝ)*(∫ p,SurveyPropagation.logCost p ∂(productLaw r.k (by omega) x:Measure Message))
  let site := ∫ v, siteCost v.1 v.2 ∂(fields r.k (by omega) α x:Measure Pair)
  change selectedScore r.k (by omega) η a-(site-clause)≤A*d/(1-residualFactor r.k) at maxGap
  change site-finiteSite ρ w 24 1024 16≤_ at bound
  change finiteSite ρ w 24 1024 16-clause+(damping ρ w 24 0/(2^24*25)+1/10^18)+A*d/(1-residualFactor r.k)<0 at neg
  linarith only [maxGap,bound,neg]

end SPA.MomentQuadrature
