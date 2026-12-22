module
public import Gap.Statement
import all Gap.Statement
@[expose] public section


/-! A sufficient criterion at one law and a single density.
All definitions in this statement use only mathlib. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

abbrev Branch := Message × Factor × Factor

/-- An independent sibling and background fields of both signs. -/
def branches (r : ℝ) (ν : Survey) := (ν : Measure Message).prod (sides r ν)

def u (p : Branch) : ℝ := output p.2
def w (p : Branch) : ℝ := output p.2.swap
def free (p : Branch) : ℝ := 1-u p-w p

def plus (p : Branch) (t : ℝ) := (u p+free p*(t*p.1))/(1-w p*(t*p.1))
def minus (p : Branch) (t : ℝ) := u p*(1-t*p.1)/(1-u p*(t*p.1))
def h (t : ℝ) := 1/((1-t)*(1-(7/25)*t))
def g (t : ℝ) := 1/(1-(2/5)*t)

def testI (t : ℝ) (p : Branch) :=
  deriv (plus p) t ^ 2 * h (plus p t) + deriv (minus p) t ^ 2 * h (minus p t)

def testJ (t : ℝ) (p : Branch) :=
  (p.1:ℝ)*free p/(1-w p*(t*p.1))*g (plus p t)

def Stability (r : ℝ) (ν : Survey) : Prop :=
  (428/1000 < (∫ x, (x:ℝ) ∂(ν : Measure Message)) ∧
    (∫ x, (x:ℝ) ∂(ν : Measure Message)) < 430/1000) ∧
  ∀ t ∈ Ico (0:ℝ) 1,
    Integrable (testI t) (branches r ν) ∧
    3*r * (∫ p, testI t p ∂branches r ν) ≤ (99/100)*h t ∧
    Integrable (testJ t) (branches r ν) ∧
    3*r * (∫ p, testJ t p ∂branches r ν) ≤ (99/100)*g t

def Information (r : ℝ) (ν : Survey) : Prop :=
  ∀ (ρ : Measure Observation), IsProbabilityMeasure ρ →
    ρ.map Prod.fst = (ν : Measure Message) → ConditionalMean ρ →
    functional r ρ ≤ 0

/-- No assumption about convergence to the input law or uniqueness of
the zero enters this implication. -/
def Hypotheses (r : ℝ) (ν : Survey) : Prop :=
  r ∈ Icc (420/100 : ℝ) (428/100) ∧
  (sides r ν).map output = (ν : Measure Message) ∧
  Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message) ∧
  (∫ x, (1-(x:ℝ))⁻¹ ∂(ν : Measure Message)) ≤ 14/3 ∧
  Zero r ν ∧ Stability r ν ∧ Information r ν

def Criterion : Prop := ∀ (r : ℝ) (ν : Survey), Hypotheses r ν → Threshold r

def Characterization : Prop :=
  ∀ r : ℝ, (∃ ν : Survey, Hypotheses r ν) ↔ Threshold r

end Random3SAT
