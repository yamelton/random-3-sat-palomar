module
public import ThreeSat.Approximation.Criterion
import all ThreeSat.Approximation.Criterion
public import ThreeSat.Extremum.Close
import all ThreeSat.Extremum.Close
@[expose] public section


/-! Transfer from the actual conditional mean and the expectation of the
logarithmic expression to the high probability lower bound. -/
open MeasureTheory Set Filter ThreeSat.Info ThreeSat.Tree
open scoped NNReal Topology
noncomputable section

namespace ThreeSat.Info

theorem Experiment.Calibrated.martingale {E : Experiment} (h : E.Calibrated) :
    E.Martingale := by
  intro f hf hr
  have h₁ : Integrable (fun p => X p * f p.1) E.law := by
    refine bounded' (X_meas.mul (hf.comp measurable_fst)) (b:=1) (fun p => ?_)
    exact ⟨mul_nonneg (Xr p).1 (hr p.1).1,mul_le_one₀ (Xr p).2 (hr p.1).1 (hr p.1).2⟩
  have h₂ : Integrable (fun p => x p * f p.1) E.law := by
    refine bounded' (x_meas.mul (hf.comp measurable_fst)) (b:=1) (fun p => ?_)
    exact ⟨mul_nonneg (xr p).1 (hr p.1).1,mul_le_one₀ (xr p).2.le (hr p.1).1 (hr p.1).2⟩
  have he := (Extremum.general h hf (bounded' hf hr)).eq
  simp_rw [sub_mul] at he
  rw [integral_sub h₁ h₂] at he
  exact sub_eq_zero.mp he

theorem Experiment.martingale_iff (E : Experiment) : E.Martingale ↔ E.Calibrated :=
  ⟨E.martingale_calibrated,Experiment.Calibrated.martingale⟩

theorem information_iff {P : Process} {r : ℝ} (hb : Balanced P r) :
    Information P r ↔ MomentComparison P r := by
  refine ⟨?_,fun h => h.information hb⟩
  intro h E hp hc
  rw [← E.value_eq hb hp]
  exact h E hp hc.martingale

end ThreeSat.Info

namespace ThreeSat.Criterion

theorem lower {P : Process} {r : ℝ} (hr : 63/10 ≤ (P.rate:ℝ))
    (he : (P.rate:ℝ) = 3*r/2) (hb : Balanced P r) (h : Information P r) :
    r ≤ OAI.FixedClauseThreshold.limitingCenter 3 :=
  Approximation.lower hr he hb ((information_iff hb).mp h)

theorem below {P : Process} {r : ℝ} (hr : 63/10 ≤ (P.rate:ℝ))
    (he : (P.rate:ℝ) = 3*r/2) (hb : Balanced P r) (h : Information P r) :
    SatisfiableBelow r :=
  Approximation.below hr he hb ((information_iff hb).mp h)

end ThreeSat.Criterion
