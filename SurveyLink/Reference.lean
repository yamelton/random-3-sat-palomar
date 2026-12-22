module
public import CertifiedDecision
public import SurveyLink.Trial
import all SurveyLink.Trial
public meta import SurveyLink.Trial
public import SPAnalysis.SignLog
import all SPAnalysis.SignLog
public meta import SPAnalysis.SignLog
public import SPAnalysis.VariationalPanel
import all SPAnalysis.VariationalPanel
public meta import SPAnalysis.VariationalPanel
public import ThreeSat.Reference.Distance
import all ThreeSat.Reference.Distance
public meta import ThreeSat.Reference.Distance
@[expose] public section


/-! Interpretation of the finite tables in the published fixed-point
problem. Both the score and the residual here refer to genuine laws. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


theorem atom_total : mass (singles atoms) = Reference.unit := by record_decision
theorem atom_sites : OnMsg Reference.unit (singles atoms) := by
  have hh : (singles atoms).all
      (fun p => decide (0 ≤ p.1 ∧ p.1 < Reference.unit ∧ 0 ≤ p.2)) = true := by record_decision
  simpa only [List.all_eq_true,decide_eq_true_eq] using! hh

theorem atom_moments (i : ℕ) :
    moment ξ i = average Reference.unit (singles atoms) (·^i) := by
  rw [ξ,moment_eq,Propagation.average,atom_total]
  have he (L : Atoms) :
      (((L.map fun p => (p.2:ℚ)*((p.1:ℚ)/2^65)^i).sum : ℚ):ℝ) =
        eval Reference.unit (singles L) (·^i) := by
    induction L with
    | nil => simp [singles]
    | cons p L ih =>
      rw [List.map_cons,List.sum_cons,Rat.cast_add,ih,
        show singles (p::L) = ((p.1:ℤ),(p.2:ℤ))::singles L from rfl,eval_cons]
      simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat,
        Int.cast_natCast,Reference.unit,Int.cast_pow,Int.cast_ofNat]
  unfold rationalMoment rationalAverage
  rw [show trial.xden = 2^65 by rfl,show trial.wden = 2^65 by rfl,
    show trial.atoms = atoms from rfl,Rat.cast_div]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_ofNat,he]
  simp only [Reference.unit,Int.cast_pow,Int.cast_ofNat]

theorem atom_survey : Survey (ξ : Measure Message) atoms :=
  ⟨atom_sites,atom_total,atom_moments⟩

def warning := productLaw 2 (by decide) ξ

theorem law_realizes : Realizes (warning : Measure Message) atoms :=
  atom_survey.realizes (fun i => productLaw_moment _ _ ξ i)

theorem field_log : SmallLog (field (warning : Measure Message)) := by
  have hf : finiteInverse warning := finiteInverse_productLaw _ _ _ trial_cap.1
  have h := Fourier.sign_log_mean freq warning hf
  have hc : inverseMoment warning ≤ 14/3 :=
    (inverse_productLaw_le _ _ _ trial_cap.1).trans trial_cap.2
  have hw : (∫ x, logCost x ∂(warning : Measure Message)) ≤ 14/3 :=
    (integral_mono (admissible_of_finiteInverse _ hf) hf logCost_le_inverse).trans hc
  change SmallLog (signLaw freq warning : Measure Factor)
  refine ⟨(Fourier.log_factor_int freq warning hf).1,?_⟩
  rw [h]
  exact (mul_le_mul_of_nonneg_left hw freq.coe_nonneg).trans
    ((mul_le_mul_of_nonneg_right intensity_range.2 (by norm_num)).trans (by norm_num))

theorem center_rate : countRate 3 Reference.center.toNNReal = freq := by
  ext
  norm_num [freq,intensity,Reference.center,countRate]
  rfl

theorem center_score :
    |score 3 (by decide) Reference.center.toNNReal ξ| ≤ 23/10^23 := by
  have hs := score_bound atom_survey (ν:=(warning : Measure Message))
    (ω:=(productLaw 3 (by decide) ξ : Measure Message))
    (fun i => productLaw_moment _ _ ξ i) (fun i => productLaw_moment _ _ ξ i) field_log
  rw [score_eq,rootCost,fields,center_rate,Real.coe_toNNReal _ (by norm_num [Reference.center])]
  exact hs

theorem center_residual {w : ℕ → ℝ} (hw : Weight w) :
    squaredDistance w (update 3 (by decide) Reference.center.toNNReal ξ) ξ ≤ 2/10^26 := by
  change (∑' j, w j*(Stability.moment
    (output (signLaw (countRate 3 Reference.center.toNNReal) warning : Measure Factor)) (j+1)-
    moment ξ (j+1))^2) ≤ 2/10^26
  rw [center_rate]
  exact distance_bound atom_survey law_realizes hw

end ThreeSat.Link
