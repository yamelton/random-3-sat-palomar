module
public import Mathlib
@[expose] public section


/-!
The mathematical claim, stated using mathlib alone.

Each clause specifies a set of three variables and their satisfying
signs. A formula is an ordered list of independent draws. The survey
update starts at the point mass at one half. Both logarithms must be
integrable at the selected law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

abbrev Clause (n : ℕ) :=
  Σ s : ↥((Finset.univ : Finset (Fin n)).powersetCard 3), ↥s.val → Bool

def Sat {n m : ℕ} (f : Fin m → Clause n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j, ∃ i : ↥(f j).1.val, σ i.val = (f j).2 i

def probability (n m : ℕ) : ℝ :=
  (Fintype.card {f : Fin m → Clause n // Sat f} : ℝ) / (8 * (n.choose 3 : ℝ))^m

def Threshold (r : ℝ) : Prop :=
  0 < r ∧
  (∀ c : ℝ, 0 ≤ c → c < r →
    Tendsto (fun n : ℕ => probability n ⌊c * n⌋₊) atTop (𝓝 1)) ∧
  (∀ c : ℝ, r < c →
    Tendsto (fun n : ℕ => probability n ⌊c * n⌋₊) atTop (𝓝 0))

abbrev Message := Ico (0 : ℝ) 1
abbrev Factor := Ioc (0 : ℝ) 1
abbrev Survey := ProbabilityMeasure Message

def pair (x : Fin 2 → Message) : Message :=
  ⟨(x 0 : ℝ) * (x 1 : ℝ), mul_nonneg (x 0).2.1 (x 1).2.1,
    (mul_le_of_le_one_right (x 0).2.1 (x 1).2.2.le).trans_lt (x 0).2.2⟩

def absence {d : ℕ} (x : Fin d → Message) : Factor :=
  ⟨∏ i, (1 - (x i : ℝ)), Finset.prod_pos fun i _ => sub_pos.mpr (x i).2.2,
    Finset.prod_le_one₀ (fun i _ => (sub_pos.mpr (x i).2.2).le)
      (fun i _ => sub_le_self _ (x i).2.1)⟩

/-- Each of the two signs uses an independent Poisson number of
warnings. Each warning is the product of two independent messages. -/
def sides (r : ℝ) (μ : Survey) : Measure (Factor × Factor) :=
  let w := (Measure.pi (fun _ : Fin 2 => (μ : Measure Message))).map pair
  let a := (poissonMeasure (3*r/2).toNNReal).bind fun d =>
    (Measure.pi (fun _ : Fin d => w)).map absence
  a.prod a

def z (p : Factor × Factor) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) - (p.1 : ℝ) * (p.2 : ℝ)

def output (p : Factor × Factor) : Message := by
  have ha := mul_nonneg p.1.2.1.le (sub_nonneg.mpr p.2.2.2)
  have he : z p = (p.1 : ℝ) * (1-(p.2 : ℝ)) + (p.2 : ℝ) := by unfold z; ring
  have hz : 0 < z p := he.symm ▸ add_pos_of_nonneg_of_pos ha p.2.2.1
  refine ⟨(p.1 : ℝ) * (1-(p.2 : ℝ)) / z p, div_nonneg ha hz.le, (div_lt_one hz).mpr ?_⟩
  rw [he]
  exact lt_add_of_pos_right _ p.2.2.1

def Iterates (r : ℝ) (μ : ℕ → Survey) : Prop :=
  (μ 0 : Measure Message) = Measure.dirac ⟨1/2, by constructor <;> norm_num⟩ ∧
  ∀ t, (μ (t+1) : Measure Message) = (sides r (μ t)).map output

def siteLog (p : Factor × Factor) : ℝ := Real.log (z p)
def clauseLog (x : Fin 3 → Message) : ℝ := Real.log (1 - ∏ i, (x i : ℝ))

def Zero (r : ℝ) (μ : Survey) : Prop :=
  let triples := Measure.pi (fun _ : Fin 3 => (μ : Measure Message))
  Integrable siteLog (sides r μ) ∧ Integrable clauseLog triples ∧
  (∫ p, siteLog p ∂sides r μ) = 2*r*(∫ x, clauseLog x ∂triples)

def Prediction (r : ℝ) : Prop :=
  r ∈ Icc (420/100 : ℝ) (428/100) ∧
  ∃ (μ : ℕ → Survey) (ν : Survey), Iterates r μ ∧ Tendsto μ atTop (𝓝 ν) ∧ Zero r ν

def Claim : Prop :=
  (∃! r : ℝ, Prediction r) ∧ (∀ r : ℝ, Prediction r ↔ Threshold r) ∧
  (∀ r : ℝ, Threshold r → |r - 426678429402444381061/10^20| ≤ 325/10^23)

end Random3SAT
