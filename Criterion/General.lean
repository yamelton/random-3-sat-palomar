module
public import Criterion.Statement
import all Criterion.Statement
@[expose] public section


/-! The qualitative version of the stability test. The first weight
can be any function comparable to the inverse gap on [0,1).
Integrability below refers to the displayed random variables for each
fixed input t. -/
open MeasureTheory Set
noncomputable section

namespace Random3SAT

def weighted (φ : ℝ → ℝ) (t : ℝ) (p : Branch) : ℝ :=
  deriv (plus p) t ^ 2 * φ (plus p t) + deriv (minus p) t ^ 2 * φ (minus p t)

def GeneralStability (r : ℝ) (ν : Survey) : Prop :=
  (428/1000 < (∫ x, (x:ℝ) ∂(ν : Measure Message)) ∧
    (∫ x, (x:ℝ) ∂(ν : Measure Message)) < 430/1000) ∧
  ∃ (φ : ℝ → ℝ) (l u b : ℝ), 0 < l ∧ 0 < u ∧ b < 1 ∧
    (∀ t ∈ Ico (0:ℝ) 1, l*(1-t)⁻¹ ≤ φ t ∧ φ t ≤ u*(1-t)⁻¹) ∧
    ∀ t ∈ Ico (0:ℝ) 1,
      Integrable (weighted φ t) (branches r ν) ∧
      3*r * (∫ p, weighted φ t p ∂branches r ν) ≤ b * φ t ∧
      Integrable (testJ t) (branches r ν) ∧
      3*r * (∫ p, testJ t p ∂branches r ν) ≤ b * g t

def GeneralHypotheses (r : ℝ) (ν : Survey) : Prop :=
  r ∈ Icc (420/100 : ℝ) (428/100) ∧
  (sides r ν).map output = (ν : Measure Message) ∧
  Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message) ∧
  (∫ x, (1-(x:ℝ))⁻¹ ∂(ν : Measure Message)) ≤ 14/3 ∧
  Zero r ν ∧ GeneralStability r ν ∧ Information r ν

def GeneralCriterion : Prop := ∀ (r : ℝ) (ν : Survey), GeneralHypotheses r ν → Threshold r

end Random3SAT
