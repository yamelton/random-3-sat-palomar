module
public import SPAnalysis.ProductTrialMeasure
import all SPAnalysis.ProductTrialMeasure
public import SPAnalysis.CheckedLogRange
import all SPAnalysis.CheckedLogRange
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation
namespace SPA

theorem ok_add_inputs {a b : I} (h : ok (add a b)=true) : ok a=true ∧ ok b=true := by
  by_contra! no
  have bad : (ok a && ok b)=false := by simpa using no
  have e : add a b=invalid := by rw [add,bad]; rfl
  rw [e] at h; contradiction

/-- In a successful expectation the interval evaluation at every site succeeded. -/
theorem ok_at_atoms {l : Law} {F : I → I} (good : ok (expectation l F)=true) :
    ∀ p∈l, ok (F p.1)=true := by
  have fold (xs : Law) (start : I)
      (pass : ok (xs.foldl (fun v p => add v (mul p.2 (F p.1))) start)=true) :
      ok start=true ∧ ∀ p∈xs,ok (F p.1)=true := by
    induction xs generalizing start with
    | nil => exact ⟨pass,by simp⟩
    | cons x xs ih =>
      obtain ⟨step,rest⟩ := ih _ pass
      obtain ⟨init,prod⟩ := ok_add_inputs step
      exact ⟨init,fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ (I.valid_factors prod).2) (rest p)⟩
  exact (fold l zero good).2

private theorem one_repr : one.Contains 1 := by simpa [one] using I.contains_whole 1

theorem contains_trial_log {p : I} {z : ℝ} (hp : p.Contains z) (good : ok (logCost p)=true) :
    (logCost p).Contains (-Real.log (1-z)) := by
  have valid : ok (logBelowOne (sub one p))=true := by simpa [logCost,ok,neg] using good
  exact I.contains_neg (I.contains_logBelowOne (I.contains_sub one_repr hp) valid)

abbrev trialProducts (r : Trial) (n : ℕ) := products (atoms r) n

/-- The finite expectation represents integration against the actual iid product measure. -/
theorem contains_trial_expectation (r : Trial) (hr : TrialLaw.Valid r) (n : ℕ) (hn : 0<n)
    (F : I → I) (f : ℝ → ℝ)
    (point : ∀ p∈trialProducts r n, ∀ z : ℝ,p.1.Contains z → (F p.1).Contains (f z)) :
    (expectation (trialProducts r n) F).Contains
      (∫ z : Message,f (z:ℝ) ∂(productLaw n hn (TrialLaw.law r hr):Measure Message)) := by
  rw [product_trial_expectation]
  exact contains_average (products_represent (atoms_represent r hr) n) F f
    (fun p hp z _ => point p hp z.1)

theorem contains_trial_costs (r : Trial) (hr : TrialLaw.Valid r) (n : ℕ) (hn : 0<n)
    (good : ok (expectation (trialProducts r n) logCost)=true) :
    (expectation (trialProducts r n) logCost).Contains
      (∫ z : Message,SurveyPropagation.logCost z ∂(productLaw n hn (TrialLaw.law r hr):Measure Message)) ∧
    (expectation (trialProducts r n) fun p => powI (logCost p) 2).Contains
      (∫ z : Message,(SurveyPropagation.logCost z)^2 ∂(productLaw n hn (TrialLaw.law r hr):Measure Message)) := by
  have hv := ok_at_atoms good
  exact ⟨contains_trial_expectation r hr n hn _ (fun z => -Real.log (1-z))
      (fun p hp _ hz => contains_trial_log hz (hv p hp)),
    contains_trial_expectation r hr n hn _ (fun z => (-Real.log (1-z))^2)
      (fun p hp _ hz => I.contains_powI (contains_trial_log hz (hv p hp)) 2)⟩

theorem contains_trial_field_cap (r : Trial) (hr : TrialLaw.Valid r) (n : ℕ) (hn : 0<n)
    {rate : I} {intensity : ℝ} (rate_ok : rate.Contains intensity)
    (good : ok (fieldCap (trialProducts r n) rate)=true) :
    (fieldCap (trialProducts r n) rate).Contains
      (intensity * ∫ z : Message,(z:ℝ)^2/(1-(z:ℝ)) ∂(productLaw n hn (TrialLaw.law r hr):Measure Message)) := by
  have gv := ok_at_atoms (I.valid_factors good).2
  apply I.contains_mul rate_ok
  apply contains_trial_expectation r hr n hn _ (fun z => z^2/(1-z))
  intro p hp z hz
  have pos := (I.valid_divisors (gv p hp)).2
  simpa only [pow_two] using I.contains_divPos (I.contains_mul hz hz) (I.contains_sub one_repr hz) pos

end SPA
