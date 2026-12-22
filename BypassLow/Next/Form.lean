module
public import BypassLow.Next.Schur
import all BypassLow.Next.Schur
public import ThreeSat.Polarized.Cost
import all ThreeSat.Polarized.Cost
@[expose] public section


/-! The same blend controls the finite sums and their integral limit.
Only the Schur inequalities for the new vector are assumed here. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace BypassNext
open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin ThreeSat.Polarized

def mix (p : Pair) (f : Pair → ℝ) := (338*f p+171*f (balance p))/480
def test (j : ℕ) (p : Pair) := mix p (fun v => target (U v) (W v) j)
def SchurCheck (P : Process) : Prop :=
  ∀ j, β * moment P.data.ν (j+1) * (∫ p, test j p ∂P.data.law) ≤ hvec j

theorem test_mem (j : ℕ) (p : Pair) : test j p ∈ Icc (0:ℝ) 1061 := by
  have h := targ_range (legal p) j
  have k := targ_range (legal (balance p)) j
  unfold test mix
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

theorem test_anti (p : Pair) : Antitone (fun j => test j p) := by
  intro i j hij
  unfold test mix
  have h := targ_anti (legal p) hij
  have k := targ_anti (legal (balance p)) hij
  linarith

section
variable (P : Process) (E : Experiment)

theorem test_mean (j : ℕ) :
    Mean P.data.law (test j) (∫ p, test j p ∂P.data.law) := by
  refine Mean.of_int ((integrable_const (1061:ℝ)).mono' ?_ (ae_of_all _ fun p => ?_))
  · exact (show Measurable (test j) by unfold test mix target row ratio free; fun_prop).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (test_mem j p).1]; exact (test_mem j p).2

def partialValue (E : Experiment) (n : ℕ) (p : Pair) :=
  mix p (fun v => short n (U v) (W v) E)
def fullValue (E : Experiment) (p : Pair) :=
  mix p (fun v => full (U v) (W v) E)

theorem partial_m (n : ℕ) : Measurable (partialValue E n) := by
  have hm := (short_m E n).comp (U_measurable.prodMk W_measurable)
  exact ((hm.const_mul _).add ((hm.comp bal_m).const_mul _)).div_const _

theorem partial_limit (p : Pair) :
    Tendsto (fun n => partialValue E n p) atTop (𝓝 (fullValue E p)) :=
  (((short_lim (legal p) E).const_mul _).add
    ((short_lim (legal (balance p)) E).const_mul _)).div_const _

theorem partial_le (n : ℕ) (p : Pair) :
    ‖partialValue E n p‖ ≤ 2*(∫ z, xGap z ∂E.law) := by
  have h := abs_le.mp (short_bound (legal p) E n)
  have k := abs_le.mp (short_bound (legal (balance p)) E n)
  rw [partialValue,mix,Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2,k.1,k.2])

theorem partial_int (n : ℕ) : Integrable (partialValue E n) P.data.law :=
  (integrable_const _).mono' (partial_m E _).aestronglyMeasurable (ae_of_all _ (partial_le E n))

theorem main_limit :
    Tendsto (fun n => ∫ p, partialValue E n p ∂P.data.law)
      atTop (𝓝 (∫ p, fullValue E p ∂P.data.law)) :=
  tendsto_integral_of_dominated_convergence _
    (fun n => (partial_m E n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (partial_le E n)) (ae_of_all _ (partial_limit E))

end

variable {E : Experiment} {P : Process}

theorem finite_major (E : Experiment) (n : ℕ) (p : Pair) :
    partialValue E n p ≤ ∑ i ∈ range n, ∑ j ∈ range n,
      ((test j p + test j p.swap)/2) * (Info.weight i * E.deficit i j^2/hvec j) := by
  rw [partialValue,mix,div_le_iff₀ (by norm_num : (0:ℝ) < 480)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (short_upper (legal p) E n) (by norm_num : (0:ℝ) ≤ 338))
    (mul_le_mul_of_nonneg_left (short_upper (legal (balance p)) E n)
      (by norm_num : (0:ℝ) ≤ 171))).trans_eq ?_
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

#print axioms form_bound

end BypassNext
