module
public import SurveyLink.Statement
import all SurveyLink.Statement
public import ThreeSat.Windows.All
import all ThreeSat.Windows.All
@[expose] public section


/-!
The selected survey-propagation zero is the random 3-SAT threshold.
The only numerical inputs in this file are consequences of the verified
window cover and of the estimate on the selected zero.
-/
open Filter Set OAI.FixedClauseThreshold SurveyPropagation
open scoped Topology

namespace ThreeSat

namespace Link

theorem middle : Middle := from_cover Window.coverage

theorem comparison : Info.MomentComparison process rSP :=
  comparison_of_middle middle

/-- The lower bound on the limiting center. -/
theorem sp_lower : rSP ≤ limitingCenter 3 :=
  lower_of_comparison comparison

/-- The high-probability form of the lower bound. -/
theorem below : SatisfiableBelow rSP :=
  below_of_comparison comparison

theorem threshold : limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  ⟨le_antisymm threshold_le_SP sp_lower, positive, below, unsatisfiable_above⟩

theorem center_interval :
    |limitingCenter 3 - 426678429402444381061/10^20| ≤ 325/10^23 := by
  rw [threshold.1]
  exact sharp

theorem precise_lower : 426678429402444381060675/10^23 ≤ limitingCenter 3 := by
  linarith only [(abs_le.mp center_interval).1]

theorem distinct : DistinctThreshold rSP := threshold.2.distinct

theorem unordered : SetThreshold rSP := threshold.2.unordered

theorem sequences {m : ℕ → ℕ} {c : ℝ} (hc : Density m c) :
    (c < rSP → Tendsto (fun n => properSATProbability n 3 (m n)) atTop (𝓝 1)) ∧
    (rSP < c → Tendsto (fun n => properSATProbability n 3 (m n)) atTop (𝓝 0)) :=
  ⟨threshold.2.sequence_below hc,threshold.2.sequence_above hc⟩

end Link

/-- For independent clauses, a density is the threshold if and only if
the ordinary survey iteration converges to a law of score zero there,
within the stated search interval. No hypothesis is made on the
probability of satisfiability at the critical density. -/
theorem random_three_sat (r : ℝ) :
    (r ∈ Icc (420/100 : ℝ) (428/100) ∧
      ∃ μ : Law, Tendsto (ordinary 3 (by decide) r.toNNReal) atTop (𝓝 μ) ∧
        score 3 (by decide) r.toNNReal μ = 0) ↔
    (0 < r ∧
      (∀ c : ℝ, 0 ≤ c → c < r →
        Tendsto (fun n : ℕ => properSATProbability n 3 ⌊c * n⌋₊) atTop (𝓝 1)) ∧
      (∀ c : ℝ, r < c →
        Tendsto (fun n : ℕ => properSATProbability n 3 ⌊c * n⌋₊) atTop (𝓝 0))) :=
  Link.from_threshold Link.threshold.2 r

/-- In particular, both descriptions hold at the same unique density. -/
theorem unique_threshold : ∃! r : ℝ, SurveyPrediction r ∧ IsThreshold r ∧ SetThreshold r :=
  ⟨Link.rSP,⟨Link.prediction,Link.threshold.2,Link.unordered⟩,
    fun r h => (Link.prediction_iff r).mp h.1⟩

end ThreeSat
