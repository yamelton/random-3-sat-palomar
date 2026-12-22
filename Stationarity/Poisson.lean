module
public import Stationarity.Row
import all Stationarity.Row
public import Mathlib.Probability.Distributions.Poisson.Basic
@[expose] public section


/-! The two signs are independent under the reference law and each sees
Poisson((d+1) r/2) clauses with d incoming reports per clause (d ≥ 1).
The product of two such rows occurs inside siteCost. -/
open MeasureTheory
noncomputable section
namespace Stationarity

def signCounts (d : ℕ) (r : ℝ) : ProbabilityMeasure ℕ :=
  ⟨ProbabilityTheory.poissonMeasure ((r*((d:ℝ)+1)/2).toNNReal), inferInstance⟩

def poissonRow (d : ℕ) (r : ℝ) : Law → Law := iidRow (signCounts d r) d

def poissonSite (d : ℕ) (r : ℝ) : Law → ℝ := siteCost (poissonRow d r)

def poissonScore (d : ℕ) (r : ℝ) := scoreOf d r (poissonSite d r)

theorem poisson_endpoints (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ) :
    poissonScore d r (silent ρ) = 0 ∧
    (poissonScore d r (perfect ρ) = 0 ↔ AtCrossing ρ (poissonRow d r) d r) :=
  ⟨score_silent (iidRow_rule (signCounts d r) d) ρ d r,
    score_perfect (iidRow_rule (signCounts d r) d) ρ d r⟩

/-- All estimates external to the stationary reduction remain explicit. -/
theorem poisson_information {ρ : ProbabilityMeasure UnitI} {r : ℝ} {T : Law → Law}
    (M : SiteModel ρ 2 r (poissonSite 2 r) T)
    (hz : AtCrossing ρ (poissonRow 2 r) 2 r)
    (H : Law → ℝ) (Ha lo hi : ℝ)
    (polar : ∀ Q ∈ admissible ρ, T Q = Q → H Q < lo →
      Nonempty (PolarCase ρ Q r (poissonScore 2 r Q)))
    (interior : ∀ Q ∈ admissible ρ, T Q = Q → lo ≤ H Q → H Q ≤ hi →
      poissonScore 2 r Q < 0)
    (small : ∀ Q ∈ admissible ρ, T Q = Q → hi < H Q →
      Nonempty (SmallCase ρ Q r (poissonScore 2 r Q) (Ha-H Q))) :
    ∀ Q ∈ admissible ρ, poissonScore 2 r Q ≤ 0 ∧
      (poissonScore 2 r Q = 0 ↔ RevealsNothing Q ∨ RevealsBit Q) :=
  crossing_information (iidRow_rule (signCounts 2 r) 2) M hz H Ha lo hi polar interior small

end Stationarity
