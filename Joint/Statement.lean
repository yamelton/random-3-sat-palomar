module
public import Joint.Energy
import all Joint.Energy
@[expose] public section


/-! The two published statements at k = 3 in the input coordinates of §1.
For the sampling spaces and the update from δ_(1/2), see ThreeSat.Problem,
Manuscript.Statement and Joint.Energy. This statement imports no certificate
generator or port of the higher-k proof. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology ENNReal
noncomputable section

namespace Random3SAT.Published

abbrev Mark := Ioo (0 : ℝ) 1

structure Input where
  rate : ℝ
  positive : 0 < rate
  law : ProbabilityMeasure Mark
  finiteLog : Integrable (fun p : Mark => -Real.log (1-(p:ℝ))) (law : Measure Mark)

/-- Product of one minus each mark in an independent Poisson list. -/
def productLaw (x : Input) : Measure I :=
  (poissonMeasure x.rate.toNNReal).bind fun n =>
    (Measure.pi (fun _ : Fin n => (x.law : Measure Mark))).map (fun p =>
      ⟨∏ i, (1-(p i:ℝ)), Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (p i).2.2.le),
       Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (p i).2.2.le)
         (fun i _ => sub_le_self _ (p i).2.1.le)⟩)

def S (x : Input) : ℝ :=
  -(∫ p, Real.log ((p.1:ℝ) + p.2 - (p.1:ℝ)*p.2) ∂(productLaw x).prod (productLaw x))

def moment (x : Input) (j : ℕ) : ℝ := x.rate * ∫ p, (p:ℝ)^j ∂(x.law : Measure Mark)

def term (x : Input) (i : ℕ) : ℝ := moment x (i+1) ^ ((3:ℝ)/2) / (i+1:ℝ)
def B (x : Input) := ∑' i, term x i
def R (x : Input) := (32/27) * (B x / S x)^2
def alpha : ℝ := sInf (range R)

/-- Compare measures on the same ambient interval. Both have zero endpoint mass. -/
def intensity (x : Input) : Measure I :=
  ENNReal.ofReal x.rate • (x.law : Measure Mark).map (fun p => ⟨p.val,p.2.1.le,p.2.2.le⟩)

def requests (r : ℝ) (ν : Survey) : Measure I :=
  ENNReal.ofReal (3*r/2) •
    (((Measure.pi (fun _ : Fin 2 => (ν : Measure Message))).map
      (fun p => (⟨(pair p).val,(pair p).2.1,(pair p).2.2.le⟩ : I))).restrict
      {p : I | 0 < (p:ℝ)})

def ZeroLaw (r : ℝ) (ν : Survey) : Prop :=
  Integrable (fun p : Message => -Real.log (1-(p:ℝ))) (ν : Measure Message) ∧
  (0 < ∫ p, (p:ℝ) ∂(ν : Measure Message)) ∧
  (sides r ν).map output = (ν : Measure Message) ∧ Zero r ν

def Theorem_1_1 : Prop :=
  IsLeast (range R) alpha ∧ Threshold alpha ∧ Sampling alpha ∧ Joint.ProperEnergy alpha ∧
    |alpha - 4.26678429402444381061| < 0.000000000000000000004

def Proposition_7_4 : Prop :=
  (∀ r : ℝ, Prediction r ↔ r = alpha) ∧
  (∀ x : Input, R x = alpha ↔ ∃ ν : Survey, ZeroLaw alpha ν ∧ intensity x = requests alpha ν) ∧
  (∀ ν : Survey, ZeroLaw alpha ν →
    ∃ x : Input, intensity x = requests alpha ν ∧ R x = alpha) ∧
  (∀ (μ : ℕ → Survey) (ν : Survey), Iterates alpha μ → Tendsto μ atTop (𝓝 ν) →
    ZeroLaw alpha ν ∧ ∃ x : Input, intensity x = requests alpha ν ∧ R x = alpha)

end Random3SAT.Published

