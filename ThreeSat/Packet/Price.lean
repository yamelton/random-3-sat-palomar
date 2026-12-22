module
public import ThreeSat.Packet.Moment
import all ThreeSat.Packet.Moment
@[expose] public section


/-! The finite positive rule approximates the cost in either tangent
comparison. There is no assumption on a moment tail of the refinement. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Coordinate ThreeSat.Tree ThreeSat.Mellin
open scoped NNReal

def cost (Y Z : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range left.size, ∑ j ∈ range right.size, W i j * price (Z i j) (Y i j)

def budgetH (Y : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :=
  ∑ i ∈ range left.size, ∑ j ∈ range right.size,
    T i j*F i j*(b j^2-Y i j^2)

def prior (E : Experiment) (j : ℕ) := E.b (l j+1)

variable {E D : Experiment} {P : Process}

theorem cost_eq (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    cost (C E) (C D) =
      value (E.warning.product D) false - value D.clause false / 3 - 2*value E.clause false/3 := by
  simp only [cost,value,sum_div,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [C,coef,W,price,Bool.false_eq_true,if_false,Experiment.product_c,
    Experiment.warning_c,Experiment.clause_c,h _,d _,Experiment.b,hp]
  ring

theorem cost_integral (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    totalCost E D =
      (E.warning.product D).loss - D.clause.loss/3 - 2*E.clause.loss/3 := by
  have he := ((E.warning.product D).loss_series.sub
    (D.clause.loss_series.div_const 3)).sub ((E.clause.loss_series.mul_left 2).div_const 3)
  refine (fare_total h d hp).unique (he.congr_fun ?_)
  intro m
  simp only [fare,Experiment.remaining,price,Experiment.product_c,Experiment.warning_c,
    Experiment.clause_c,h _,d _,Experiment.b,hp]
  ring

theorem loss_error {A : Experiment} (h : Budget A 3 (14/3*(14/3)*(14/3))) :
    |value A false - A.loss| ≤ 61/10^11 :=
  (integrate (b:=false) h A.loss_mean).trans (by norm_num [allowance])

theorem cost_error (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = P.data.ν) (hd : D.prior = P.data.ν) :
    |cost (C E) (C D) - totalCost E D| ≤ 122/10^11 := by
  have he := Budget.first hp
  have hv := Budget.first hd
  rw [cost_eq h d (hp.trans hd.symm),cost_integral h d (hp.trans hd.symm)]
  obtain ⟨hl,hu⟩ := abs_le.mp (loss_error (A:=E.warning.product D) ((he.product he).product hv))
  obtain ⟨h₁,h₂⟩ := abs_le.mp (loss_error (A:=E.clause) ((he.product he).product he))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (loss_error (A:=D.clause) ((hv.product hv).product hv))
  rw [abs_le]
  constructor <;> linarith only [hl,hu,h₁,h₂,h₃,h₄]

theorem H_eq (h : E.Calibrated) :
    budgetH (C E) (prior E) = value E.warning true := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [coef,if_true,w,F,T,prior,C,Experiment.warning_c,h _]; ring

theorem H_error (h : E.Calibrated) (hp : E.prior = P.data.ν) :
    |budgetH (C E) (prior E) - H E.warning| ≤ 16/10^10 := by
  have he := Budget.first hp
  rw [H_eq h]
  exact (integrate (b:=true) (E:=E.warning) (he.product he) (meanH E.warning)).trans
    (by norm_num [allowance])

end ThreeSat.Packet
