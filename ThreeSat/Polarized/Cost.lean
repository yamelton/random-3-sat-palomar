module
public import ThreeSat.Polarized.Balance
import all ThreeSat.Polarized.Balance
public import ThreeSat.Thin.Cost
import all ThreeSat.Thin.Cost
@[expose] public section


/-! Payment of the two-field form by the exact cost of the
observation. Only the column test uses properties of the survey. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


variable {E : Experiment} {P : Process}

theorem finite_major (E : Experiment) (n : ℕ) (p : Pair) :
    partialValue E n p ≤ ∑ i ∈ range n, ∑ j ∈ range n,
      ((test j p + test j p.swap)/2) * (Info.weight i * E.deficit i j^2/hvec j) := by
  rw [partialValue,mix,div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (short_upper (legal p) E n) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (short_upper (legal (balance p)) E n)
      (by norm_num : (0:ℝ) ≤ 11/10))).trans_eq ?_
  simp only [mul_sum,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [test,test,mix,mix,bal_swap,show U p.swap = W p by rfl,show W p.swap = U p by rfl,
    show W (balance p) = U (balance p) by rfl]
  ring

theorem finite_price (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hc : SchurCheck P) (i j : ℕ) :
    β*((∫ p, test j p ∂P.data.law) *
      (Info.weight i * E.warning.deficit i j^2/hvec j)) ≤ 4 * E.bill (i,j) := by
  have he := Experiment.true_price h i j
  rw [Experiment.b,hp] at he
  let c := price (moment P.data.ν (j+1)) (E.c (i+2) j)
  have hc' : 0 ≤ c := div_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (moment_nonneg _ _) (mul_nonneg (by norm_num) (E.c_range _ _).1))) (by norm_num)
  have ht := (test_mean P j).nonneg (fun p => (test_mem j p).1)
  have hw := (weight_pos i).le
  have hh := mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg β_pos.le ht) hw)
  have hh' := mul_le_mul_of_nonneg_right (hc j) (mul_nonneg hw hc')
  simp only [Experiment.bill,Experiment.b,hp,← mul_div_assoc]
  rw [div_le_iff₀ (hpos _)]
  unfold c at hh'
  linarith only [hh,hh']

theorem finite_bound (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hc : SchurCheck P) (n : ℕ) :
    β*(∫ p, partialValue E.warning n p ∂P.data.law) ≤ 4*E.cost := by
  have ht (j : ℕ) : Mean P.data.law (fun p => (test j p + test j p.swap)/2)
      (∫ p, test j p ∂P.data.law) :=
    (((test_mean P j).add (test_mean P j).swap).div 2).congr (fun _ => rfl) (by ring)
  have he := Mean.finite_sum (range n) (fun i _ => Mean.finite_sum (range n) fun j _ =>
    (ht j).mul (Info.weight i * E.warning.deficit i j^2/hvec j))
  refine (mul_le_mul_of_nonneg_left ((Mean.of_int (partial_int P E.warning n)).mono he
    (finite_major E.warning n)) β_pos.le).trans ?_
  have hw := mul_le_mul_of_nonneg_left (spent_le h n n) (by norm_num : (0:ℝ) ≤ 4)
  simp only [spent,mul_sum] at hw
  rw [sum_comm] at hw
  simp only [mul_sum]
  exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => finite_price h hp hc i j) hw

theorem form_bound (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hc : SchurCheck P) :
    β*(∫ p, fullValue E.warning p ∂P.data.law) ≤ 4*E.cost :=
  le_of_tendsto ((main_limit P E.warning).const_mul _) (Eventually.of_forall (finite_bound h hp hc))

end ThreeSat.Polarized
