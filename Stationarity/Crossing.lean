module
public import Stationarity.ClauseEndpoint
import all Stationarity.ClauseEndpoint
public import Stationarity.Site
import all Stationarity.Site
@[expose] public section


/-!
The variable normalizer is exactly one minus the product of the
probabilities that each sign receives at least one request. No log is
removed from a likelihood ratio before conditioning.
-/
open Set MeasureTheory
noncomputable section
namespace Stationarity

/-- One sign includes all its incident clauses, including the empty list. -/
structure RowRule (row : Law → Law) : Prop where
  prior : ∀ {A B : Law}, (A : Measure Square).map Prod.fst =
    (B : Measure Square).map Prod.fst →
    (row A : Measure Square).map Prod.fst = (row B : Measure Square).map Prod.fst
  silent : ∀ {Q : Law}, RevealsNothing Q → RevealsNothing (row Q)
  perfect : ∀ {Q : Law}, RevealsBit Q → RevealsBit (row Q)

/-- Both signs are independent under the reference law. Their product
is the conflict probability. The weight is in the entropy bracket. -/
def siteCost (row : Law → Law) (Q : Law) := clauseCost 1 (row Q) (row Q)

def priorCost (d : ℕ) (Q : Law) :=
  ∫ p : Square, -Real.log (1-(p.1:ℝ)) ∂(starClause d Q Q : Measure Square)

/-- Only the *ordinary* zero is used here. -/
def AtCrossing (ρ : ProbabilityMeasure UnitI) (row : Law → Law) (d : ℕ) (r : ℝ) :=
  priorCost 1 (row (silent ρ)) = r*d*priorCost d (silent ρ)

variable {row : Law → Law} {d : ℕ} {r : ℝ} {ρ : ProbabilityMeasure UnitI}

theorem site_silent (W : RowRule row) (ρ : ProbabilityMeasure UnitI) :
    siteCost row (silent ρ) = 0 := by
  have he := W.silent (silent_ae ρ)
  have hc := he.starClause he 1
  unfold RevealsNothing at hc
  unfold siteCost clauseCost
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [hc] with p hp
  rw [hp, bracket_silent]

theorem site_perfect (W : RowRule row) (ρ : ProbabilityMeasure UnitI) :
    siteCost row (perfect ρ) = priorCost 1 (row (silent ρ)) := by
  have he := W.perfect (perfect_ae ρ)
  have hc := he.starClause he 1
  unfold RevealsBit at hc
  have h := W.prior ((perfect_admissible ρ).1.trans (silent_admissible ρ).1.symm)
  let f := fun x : UnitI => -Real.log (1-(x:ℝ))
  have hm : Measurable f := by unfold f; fun_prop
  have ht := congrArg (fun m => ∫ x, f x ∂m) (starClause_prior_eq h h 1)
  simp only [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable] at ht
  refine Eq.trans ?_ ht
  unfold siteCost clauseCost
  refine integral_congr_ae ?_
  filter_upwards [hc] with p hp
  exact bracket_perfect _ _ (by rcases hp with hz|hz <;> simp [hz])

theorem score_silent (W : RowRule row) (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ) :
    scoreOf d r (siteCost row) (silent ρ) = 0 := by
  rw [scoreOf, site_silent W, clauseCost_silent, mul_zero, sub_zero]

theorem score_perfect (W : RowRule row) (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ) :
    scoreOf d r (siteCost row) (perfect ρ) = 0 ↔ AtCrossing ρ row d r := by
  rw [scoreOf, site_perfect W, clauseCost_perfect, sub_eq_zero]
  rfl

/-- A common sign-and-equality conclusion directly at the prior crossing.
The hypotheses on the middle and polar ranges are intentionally abstract. -/
theorem crossing_information {T : Law → Law}
    (W : RowRule row) (M : SiteModel ρ 2 r (siteCost row) T)
    (hz : AtCrossing ρ row 2 r)
    (H : Law → ℝ) (Ha lo hi : ℝ)
    (polar : ∀ Q ∈ admissible ρ, T Q = Q → H Q < lo →
      Nonempty (PolarCase ρ Q r (scoreOf 2 r (siteCost row) Q)))
    (interior : ∀ Q ∈ admissible ρ, T Q = Q → lo ≤ H Q → H Q ≤ hi →
      scoreOf 2 r (siteCost row) Q < 0)
    (small : ∀ Q ∈ admissible ρ, T Q = Q → hi < H Q →
      Nonempty (SmallCase ρ Q r (scoreOf 2 r (siteCost row) Q) (Ha-H Q))) :
    ∀ Q ∈ admissible ρ, scoreOf 2 r (siteCost row) Q ≤ 0 ∧
      (scoreOf 2 r (siteCost row) Q = 0 ↔ RevealsNothing Q ∨ RevealsBit Q) :=
  information_of_three_ranges M.experiment (score_silent W ρ 2 r)
    ((score_perfect W ρ 2 r).mpr hz) H Ha lo hi polar interior small

end Stationarity

