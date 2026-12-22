module
public import ThreeSat.Problem
import all ThreeSat.Problem
@[expose] public section


/-! A variational test over all message laws. The laws need not be
fixed points of the survey update. The score uses the site term minus
twice the density times the clause term. -/
open MeasureTheory Set
noncomputable section

namespace Random3SAT

def clauseCost (ν : Survey) : ℝ :=
  -(∫ x, clauseLog x ∂Measure.pi (fun _ : Fin 3 => (ν : Measure Message)))

def siteCost (c : ℝ) (ν : Survey) : ℝ :=
  -(∫ p, siteLog p ∂sides c ν)

def trialScore (c : ℝ) (ν : Survey) : ℝ :=
  2*c*clauseCost ν - siteCost c ν

/-- An admissible law is nonzero and has finite clause cost.
The site cost is then finite at every density. -/
def Admissible (ν : Survey) : Prop :=
  (0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)) ∧
  Integrable clauseLog (Measure.pi (fun _ : Fin 3 => (ν : Measure Message)))

/-- Keep a message with probability t and replace it by zero otherwise. -/
def dilute (ν : Survey) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Survey :=
  ⟨ENNReal.ofReal (1-t) • Measure.dirac (⟨0, by simp⟩ : Message) +
    ENNReal.ofReal t • (ν : Measure Message), by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.ofReal_one]⟩

/-- All admissible laws have a strictly positive score below the threshold.
At equality the score has minimum zero. Above it a negative score is attained. -/
def Variational (R : ℝ) : Prop :=
  (∀ c : ℝ, 0 < c →
    ((∀ ν : Survey, Admissible ν → 0 < trialScore c ν) ↔ c < R) ∧
    ((∀ ν : Survey, Admissible ν → 0 ≤ trialScore c ν) ↔ c ≤ R)) ∧
  IsLeast {c : ℝ | 0 < c ∧ ∃ ν : Survey, Admissible ν ∧ trialScore c ν = 0} R ∧
  (∀ c ∈ Icc (0:ℝ) R, ∀ ν : Survey, Admissible ν →
    2*c*(1-Real.sqrt (c/R))*clauseCost ν ≤ trialScore c ν) ∧
  (∀ c : ℝ, R ≤ c → ∃ ν : Survey, Admissible ν ∧
    trialScore c ν = 2*c*(1-Real.sqrt (c/R))*clauseCost ν)

end Random3SAT
