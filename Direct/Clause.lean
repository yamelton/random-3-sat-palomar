module
public import MeasurePort
public import Criterion.Statement
import all Criterion.Statement
public import ThreeSat.Info.Series
import all ThreeSat.Info.Series
public import ThreeSat.Upper.Bound
import all ThreeSat.Upper.Bound
@[expose] public section


/-! A logarithmic moment expansion for triples and for a warning.
Only the stipulated integrability of the logarithm is needed. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

def triples (ν : Survey) := copies (ν : Measure Message) 3

def cost (ν : Survey) := -(∫ x, clauseLog x ∂triples ν)

def moment (ν : Survey) := moments (ν : Measure Message)

def warnings (ν : Survey) := (copies (ν : Measure Message) 2).map pair

instance warnings_prob (ν : Survey) : IsProbabilityMeasure (warnings ν) :=
  Measure.isProbabilityMeasure_map (by unfold pair; fun_prop : Measurable pair).aemeasurable

theorem expectation (ν : Survey) (j : ℕ) :
    Mean (ν : Measure Message) (fun x => (x:ℝ)^j) (moment ν j) :=
  Mean.of_int (ThreeSat.Stability.int_message _ j)

theorem triple_moment (ν : Survey) (j : ℕ) :
    Mean (triples ν) (fun x => (∏ i, (x i:ℝ))^j) (moment ν j ^ 3) := by
  apply (Info.iid_copies (expectation ν j) 3).congr
  intro x
  rw [Finset.prod_pow]

theorem warning_moment (ν : Survey) (j : ℕ) :
    Mean (warnings ν) (fun x => (x:ℝ)^j) (moment ν j ^ 2) := by
  refine ⟨ThreeSat.Stability.int_message _ j,?_⟩
  have hm : Measurable pair := by unfold pair; fun_prop
  rw [warnings,integral_map hm.aemeasurable (by fun_prop)]
  refine ((Info.iid_copies (expectation ν j) 2).congr ?_).eq
  intro x
  rw [Fin.prod_univ_two]
  simp only [pair,mul_pow]

theorem clause_series (ν : Survey) (hi : Integrable clauseLog (triples ν)) :
    HasSum (fun j : ℕ => moment ν (j+1)^3 / (j+1:ℝ)) (cost ν) := by
  rw [cost,← integral_neg]
  refine Info.positive_sum (fun j => (triple_moment ν (j+1)).div (j+1:ℝ))
    ?_ hi.neg ?_
  · intro j x
    exact div_nonneg (pow_nonneg (prod_nonneg fun i _ => (x i).2.1) _) (by positivity)
  intro x
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg (prod_nonneg fun i _ => (x i).2.1)]
  rw [Fin.prod_univ_three]
  exact (ThreeSat.Stability.mul_mem (ThreeSat.Stability.mul_mem (x 0).2
    (Ico_subset_Icc_self (x 1).2)) (Ico_subset_Icc_self (x 2).2)).2

theorem cost_pos (ν : Survey) (hi : Integrable clauseLog (triples ν))
    (hm : 0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)) : 0 < cost ν := by
  have hx : 0 < moment ν 1 := by simpa [moment,moments] using hm
  have he := le_hasSum (clause_series ν hi) 0 (fun j _ => div_nonneg
    (pow_nonneg (ThreeSat.Stability.moment_nonneg _ _) _) (by positivity))
  simpa using lt_of_lt_of_le (by simpa using pow_pos hx 3) he

end Random3SAT.Direct
