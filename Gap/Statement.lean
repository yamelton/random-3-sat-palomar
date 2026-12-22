module
public import ThreeSat.Problem
import all ThreeSat.Problem
@[expose] public section


/-! A statement of the information inequality using only mathlib.
The two coordinates are the original and the refined probabilities.
The laws of warning pairs, clauses and sites below all record failure
probabilities. Thus, for example, the normalizer of the clause on the
first coordinate is one minus the first failure probability. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

abbrev Observation := Message × Icc (0:ℝ) 1

def prior (p : Observation) := (p.1 : ℝ)
def refined (p : Observation) := (p.2 : ℝ)

/-- The conditional expectation of the refined probability given
the prior is the prior. Bounded measurable tests suffice. -/
def ConditionalMean (ρ : Measure Observation) : Prop :=
  ∀ f : Message → ℝ, Measurable f → (∀ t, f t ∈ Icc (0:ℝ) 1) →
    (∫ p, refined p * f p.1 ∂ρ) = ∫ p, prior p * f p.1 ∂ρ

def both (p : Observation × Observation) : Observation :=
  (⟨prior p.1 * prior p.2, mul_nonneg p.1.1.2.1 p.2.1.2.1,
    (mul_le_of_le_one_right p.1.1.2.1 p.2.1.2.2.le).trans_lt p.1.1.2.2⟩,
   ⟨refined p.1 * refined p.2, mul_nonneg p.1.2.2.1 p.2.2.2.1,
    mul_le_one₀ p.1.2.2.2 p.2.2.2.1 p.2.2.2.2⟩)

def anyWarning {n : ℕ} (p : Fin n → Observation) : Observation :=
  let a := absence (fun i => (p i).1)
  (⟨1-(a:ℝ), sub_nonneg.mpr a.2.2, sub_lt_self _ a.2.1⟩,
   ⟨1-∏ i, (1-refined (p i)),
      sub_nonneg.mpr (Finset.prod_le_one₀
        (fun i _ => sub_nonneg.mpr (p i).2.2.2) (fun i _ => sub_le_self _ (p i).2.2.1)),
      sub_le_self _ (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (p i).2.2.2))⟩)

def warningLaw (ρ : Measure Observation) := (ρ.prod ρ).map both
def clauseFailure (ρ : Measure Observation) := ((warningLaw ρ).prod ρ).map both

def siteFailure (r : ℝ) (ρ : Measure Observation) :=
  let sign := (poissonMeasure (3*r/2).toNNReal).bind fun d =>
    (Measure.pi (fun _ : Fin d => warningLaw ρ)).map anyWarning
  (sign.prod sign).map both

/-- The extension of t log t at zero is zero. -/
def information (p : Observation) :=
  (1-refined p)*Real.log (1-refined p)/(1-prior p) - Real.log (1-prior p)

def functional (r : ℝ) (ρ : Measure Observation) :=
  (∫ p, information p ∂siteFailure r ρ) - 2*r*(∫ p, information p ∂clauseFailure ρ)

def explainedVariance (ρ : Measure Observation) :=
  ∫ p, (refined p - prior p)^2 ∂ρ

def remainingVariance (ρ : Measure Observation) :=
  ∫ p, refined p * (1-refined p) ∂ρ

def GapAt (r : ℝ) (ρ : Measure Observation) : Prop :=
  Integrable information (siteFailure r ρ) ∧ Integrable information (clauseFailure ρ) ∧
  functional r ρ ≤ -(8/10^6) * (min (explainedVariance ρ) (remainingVariance ρ))^2 ∧
  (functional r ρ = 0 ↔
    (∀ᵐ p ∂ρ, refined p = prior p) ∨ (∀ᵐ p ∂ρ, refined p = 0 ∨ refined p = 1))

def InformationGap : Prop :=
  ∀ (r : ℝ), Prediction r → ∀ (μ : ℕ → Survey) (ν : Survey),
    Iterates r μ → Tendsto μ atTop (𝓝 ν) →
    ∀ (ρ : Measure Observation), IsProbabilityMeasure ρ →
      ρ.map Prod.fst = (ν : Measure Message) → ConditionalMean ρ → GapAt r ρ

end Random3SAT
