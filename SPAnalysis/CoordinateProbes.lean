module
public import SPAnalysis.Metric
import all SPAnalysis.Metric
public import Mathlib.Algebra.Polynomial.Eval.Degree
@[expose] public section


noncomputable section
open Set Filter Polynomial
open scoped BigOperators Topology

namespace SurveyPropagation.Fourier

/-- A finite combination of real insertion values. Its first nonzero moment
is at order r+1. The higher moments vanish in the limit as t tends to zero. -/
private def filterPoly (r : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range r, (1-C ((2:ℝ)^(j+1))*X)

private theorem deg (r : ℕ) : (filterPoly r).natDegree ≤ r := by
  unfold filterPoly
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range r, 1 := Finset.sum_le_sum fun j _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    _ = _ := by simp

private def nodePower (h : ℕ) := (1/2:ℝ)^h
def leading (r : ℕ) : ℝ := (filterPoly r).eval (nodePower (r+1))

private theorem eval_formula (r h : ℕ) :
    (filterPoly r).eval (nodePower h) = ∏ j ∈ Finset.range r, (1-(2:ℝ)^(j+1)*nodePower h) := by
  simp [filterPoly,Polynomial.eval_prod]

private theorem product_at {j h : ℕ} (hj : j ≤ h) :
    (2:ℝ)^j*nodePower h=nodePower (h-j) := by
  unfold nodePower
  conv_lhs => rw [show h=j+(h-j) by omega,pow_add,←mul_assoc,←mul_pow]
  norm_num

private theorem vanish {h r : ℕ} (hp : 1 ≤ h) (hr : h ≤ r) : (filterPoly r).eval (nodePower h)=0 := by
  rw [eval_formula]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : h-1 < r))
  rw [show h-1+1=h by omega,product_at (le_rfl : h ≤ h),Nat.sub_self]
  norm_num [nodePower]

private theorem eval_range {h r : ℕ} (hr : r < h) :
    0 < (filterPoly r).eval (nodePower h) ∧ (filterPoly r).eval (nodePower h) ≤ 1 := by
  rw [eval_formula]
  have pos (j : ℕ) (hj : j ∈ Finset.range r) : 0 < 1-(2:ℝ)^(j+1)*nodePower h := by
    have mem := Finset.mem_range.mp hj
    rw [product_at (by omega)]
    exact sub_pos.mpr (pow_lt_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega))
  refine ⟨Finset.prod_pos pos,Finset.prod_le_one₀ (fun j hj => (pos j hj).le) (fun j _ => ?_)⟩
  exact sub_le_self _ (by unfold nodePower; positivity)

theorem leading_pos (r : ℕ) : 0 < leading r := (eval_range (by omega : r < r+1)).1

def probeSite (t : Message) (j : ℕ) : Message :=
  ⟨(t:ℝ)*nodePower j,mul_nonneg t.2.1 (by unfold nodePower; positivity),
    (mul_le_of_le_one_right t.2.1 (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))).trans_lt t.2.2⟩

def probeCoef (r : ℕ) (t : Message) (j : Fin (r+1)) : ℝ :=
  (filterPoly r).coeff j/((t:ℝ)^(r+1)*leading r)

def signal {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (h : ℕ) : ℝ :=
  ∑ i, c i*(P i:ℝ)^h

private theorem signal_eq (r : ℕ) (t : Message) (h : ℕ) :
    signal (fun j : Fin (r+1) => probeSite t j) (probeCoef r t) h =
      (t:ℝ)^h/((t:ℝ)^(r+1)*leading r)*(filterPoly r).eval (nodePower h) := by
  unfold signal probeCoef
  rw [Polynomial.eval_eq_sum_range' (by have e := deg r; omega : (filterPoly r).natDegree < r+1),←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _*((t:ℝ)*nodePower i)^h=_
  rw [mul_pow,show nodePower i^h = nodePower h^(i:ℕ) by unfold nodePower; rw [←pow_mul,←pow_mul,Nat.mul_comm]]
  ring

theorem probe_low (r : ℕ) (t : Message) {h : ℕ} (hp : 1 ≤ h) (hr : h ≤ r) :
    signal (fun j : Fin (r+1) => probeSite t j) (probeCoef r t) h=0 := by
  rw [signal_eq,vanish hp hr,mul_zero]

theorem probe_target (r : ℕ) (t : Message) (ht : 0 < (t:ℝ)) :
    signal (fun j : Fin (r+1) => probeSite t j) (probeCoef r t) (r+1)=1 := by
  rw [signal_eq]
  change (t:ℝ)^(r+1)/((t:ℝ)^(r+1)*leading r)*leading r = 1
  field_simp [ht.ne',(leading_pos r).ne']

theorem probe_tail (r : ℕ) (t : Message) (ht : 0 < (t:ℝ)) (j : ℕ) :
    |signal (fun i : Fin (r+1) => probeSite t i) (probeCoef r t) (r+1+j)| ≤
      (leading r)⁻¹*(t:ℝ)^j := by
  rw [signal_eq]
  have val := eval_range (by omega : r < r+1+j)
  have sc : (t:ℝ)^(r+1+j)/((t:ℝ)^(r+1)*leading r)=(leading r)⁻¹*(t:ℝ)^j := by
    rw [pow_add]; field_simp [ht.ne',(leading_pos r).ne']
  rw [sc,abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (leading_pos r).le) (pow_nonneg ht.le _)) val.1.le)]
  exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr (leading_pos r).le) (pow_nonneg ht.le _)) val.2

end SurveyPropagation.Fourier
