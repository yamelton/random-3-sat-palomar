module
public import SPAnalysis.PrintedColumns
import all SPAnalysis.PrintedColumns
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA

def columnDamping (rate col : I) :=
  let exponent := scale (mul rate (sub col one)) 2
  expNeg (cap exponent exponent.lo 0)

/-- The frequency-by-frequency exponential in the executable encloses the
actual characteristic-function damping for the printed trial. -/
theorem printed_damping (r : Trial) (hr : r ∈ trials) (hk : 1<r.k) (n j : ℕ) (hj : j≤1024)
    {rate : I} {ρ : ℝ≥0} (hρ : rate.Contains (ρ:ℝ))
    (good : ok (columnDamping rate (markColumns (makeMarks (trialProducts r (r.k-1))) n)[j]!)=true) :
    (columnDamping rate (markColumns (makeMarks (trialProducts r (r.k-1))) n)[j]!).Contains
      (damping ρ (productLaw (r.k-1) (by omega) (TrialLaw.law r (TrialLaw.valid_printed r hr))) n ((j:ℝ)/16)) := by
  let w := productLaw (r.k-1) (by omega) (TrialLaw.law r (TrialLaw.valid_printed r hr))
  let m := (∫ p,mark (node n ((j:ℝ)/16)) p ∂(w:Measure Message)).re
  let col := (markColumns (makeMarks (trialProducts r (r.k-1))) n)[j]!
  let ex := scale (mul rate (sub col one)) 2
  have val : col.Contains m := printed_columns r hr hk n j hj
  have oo : one.Contains 1 := by simpa [one] using I.contains_whole 1
  have packed := I.contains_scale (I.contains_mul hρ (I.contains_sub val oo)) 2
  have expBox : ex.Contains (2*(ρ:ℝ)*(m-1)) := by convert packed using 1; push_cast; ring
  have nonpos : 2*(ρ:ℝ)*(m-1) ≤ 0 := Real.exp_le_one_iff.mp (damping_le_one ρ w n ((j:ℝ)/16))
  apply I.contains_expNeg _ good
  exact I.contains_cap expBox _ _ expBox.1 (by simpa using nonpos)

theorem printed_log_costs (r : Trial) (hr : r ∈ trials) (hk : 1<r.k) :
    let law := TrialLaw.law r (TrialLaw.valid_printed r hr)
    let w := productLaw (r.k-1) (by omega) law
    let xs := trialProducts r (r.k-1)
    (expectation xs logCost).Contains (∫ p,SurveyPropagation.logCost p ∂(w:Measure Message)) ∧
    (expectation xs fun p => powI (logCost p) 2).Contains (∫ p,(SurveyPropagation.logCost p)^2 ∂(w:Measure Message)) ∧
    (expectation (trialProducts r r.k) logCost).Contains
      (∫ p,SurveyPropagation.logCost p ∂(productLaw r.k (by omega) law:Measure Message)) := by
  have guard := Bool.and_eq_true_iff.mp (List.all_eq_true.mp printed_trial_guards r hr)
  have okCost : (expectation (trialProducts r (r.k-1)) logCost).Contains
      (∫ p,SurveyPropagation.logCost p ∂(productLaw (r.k-1) (by omega) (TrialLaw.law r (TrialLaw.valid_printed r hr)):Measure Message)) := by
    apply contains_trial_expectation r (TrialLaw.valid_printed r hr) _ (by omega) _ (fun v => -Real.log (1-v))
    intro p hp z hz
    have checked := List.all_eq_true.mp guard.1 p hp
    exact contains_trial_log hz (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  exact ⟨okCost,(contains_trial_costs r (TrialLaw.valid_printed r hr) _ (by omega) (I.valid_of_contains okCost)).2,
    (contains_trial_costs r (TrialLaw.valid_printed r hr) r.k (by omega) guard.2).1⟩

end SPA
