module
public import Criterion.General
import all Criterion.General
public import Criterion.Variational
import all Criterion.Variational
public import Criterion.Finite
import all Criterion.Finite
@[expose] public section


/-! The two sampling conventions and the auxiliary energy criterion.
All definitions here and in the imported statement use only mathlib.
The word "distinct" refers to whole signed clauses. -/

open Filter MeasureTheory Set
open scoped Classical Topology
noncomputable section

namespace Random3SAT

abbrev Unordered (n m : ℕ) := {s : Finset (Clause n) // s.card = m}

def SetSat {n m : ℕ} (s : Unordered n m) : Prop :=
  ∃ σ : Fin n → Bool, ∀ C ∈ s.val, ∃ i : ↥C.1.val, σ i.val = C.2 i

/-- Uniform probability on sets of exactly m distinct signed triples. -/
def setProbability (n m : ℕ) : ℝ :=
  (Fintype.card {s : Unordered n m // SetSat s} : ℝ) / (8 * n.choose 3).choose m

def Sampling (r : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (c : ℝ), Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c) →
    (c < r →
      Tendsto (fun n => probability n (m n)) atTop (𝓝 1) ∧
      Tendsto (fun n => setProbability n (m n)) atTop (𝓝 1)) ∧
    (r < c →
      Tendsto (fun n => probability n (m n)) atTop (𝓝 0) ∧
      Tendsto (fun n => setProbability n (m n)) atTop (𝓝 0))

/-- The auxiliary model permits repeated variables, even within a clause.
The three slots are ordered and their indices and signs are independent. -/
abbrev Raw (n m : ℕ) := Fin m → (Fin 3 → Fin n) × (Fin 3 → Bool)

def NearSat {n m : ℕ} (F : Raw n m) (δ : ℝ) : Prop :=
  ∃ σ : Fin n → Bool, ((Finset.univ.filter fun j =>
    ¬ ∃ i, σ ((F j).1 i) = (F j).2 i).card : ℝ) ≤ δ*n

def nearProbability (n m : ℕ) (δ : ℝ) : ℝ :=
  (Fintype.card {F : Raw n m // NearSat F δ} : ℝ) / (2*(n:ℝ))^(3*m)

/-- The near-satisfiability side includes the exact critical density.
This is not a statement of exact satisfiability there. -/
def EnergyTransition (r : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (c : ℝ), Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c) →
    (c ≤ r → ∀ δ : ℝ, 0 < δ →
       Tendsto (fun n => nearProbability n (m n) δ) atTop (𝓝 1)) ∧
    (r < c → ∃ δ : ℝ, 0 < δ ∧
       ∀ᶠ n in atTop, nearProbability n (m n) δ < Real.exp (-(δ*n)))

/-- Existence and nontriviality of the limit throughout the specified
interval. Uniqueness concerns the iteration from one half. -/
def Selection : Prop :=
  ∀ r ∈ Icc (420/100 : ℝ) (428/100), ∃! ν : Survey,
    (∃ μ : ℕ → Survey, Iterates r μ ∧ Tendsto μ atTop (𝓝 ν)) ∧
    (sides r ν).map output = (ν : Measure Message) ∧
    Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message) ∧
    0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)

/-- No prescribed density window. Exclude the zero law by its mean. -/
def IterationZero (r : ℝ) : Prop :=
  0 < r ∧ ∃ (μ : ℕ → Survey) (ν : Survey), Iterates r μ ∧ Tendsto μ atTop (𝓝 ν) ∧
    (0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)) ∧ Zero r ν

def StationaryZero (r : ℝ) : Prop :=
  0 < r ∧ ∃ ν : Survey, (sides r ν).map output = (ν : Measure Message) ∧
    (0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)) ∧ Zero r ν

def TrialZero (r : ℝ) : Prop :=
  0 < r ∧ ∃ ν : Survey, Admissible ν ∧ trialScore r ν = 0

/-- The first positive zero is the same in three classes. There is
no claim of global uniqueness of the stationary law. -/
def GlobalZeros : Prop :=
  ∀ r : ℝ,
    (Threshold r ↔ IsLeast {d | IterationZero d} r) ∧
    (Threshold r ↔ IsLeast {d | StationaryZero d} r) ∧
    (Threshold r ↔ IsLeast {d | TrialZero d} r)

/-- A local minimum over admissible laws in the weak topology is stationary.
Every law that realizes the first zero satisfies the survey equation.
For unrestricted trial laws the full set of balanced densities is a ray. -/
def Optimality : Prop :=
  (∀ c : ℝ, 0 < c → ∀ ν : Survey, Admissible ν →
    IsLocalMinOn (trialScore c) {μ : Survey | Admissible μ} ν →
    (sides c ν).map output = (ν : Measure Message)) ∧
  (∀ c : ℝ, Threshold c → ∀ ν : Survey, Admissible ν → trialScore c ν = 0 →
    (sides c ν).map output = (ν : Measure Message)) ∧
  (∀ c : ℝ, IsLeast {d | TrialZero d} c →
    {d | TrialZero d} = Ici c ∧
    ∀ ν : Survey, Admissible ν → trialScore c ν = 0 →
      (sides c ν).map output = (ν : Measure Message))

/-- Consequences of a single law satisfying the local hypotheses. -/
def Analytic : Prop :=
  ∀ (r : ℝ) (ν : Survey), GeneralHypotheses r ν →
    Threshold r ∧ Sampling r ∧ EnergyTransition r ∧ Variational r ∧ FiniteTests r

def Conclusions (r : ℝ) : Prop :=
  |r - 426678429402444381061/10^20| < 4/10^21 ∧ Sampling r ∧ EnergyTransition r ∧
  Variational r ∧ FiniteTests r ∧
  ∀ (μ : ℕ → Survey) (ν : Survey), Iterates r μ → Tendsto μ atTop (𝓝 ν) →
    Hypotheses r ν

def GeneralCharacterization : Prop :=
  ∀ r : ℝ, (∃ ν : Survey, GeneralHypotheses r ν) ↔ Threshold r

def Paper : Prop :=
  Claim ∧ InformationGap ∧ Characterization ∧ GeneralCharacterization ∧ Selection ∧ GlobalZeros ∧
  ∀ r : ℝ, Prediction r → Conclusions r

end Random3SAT
