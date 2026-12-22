module
public import ThreeSat.Extremum.Column
import all ThreeSat.Extremum.Column
@[expose] public section


/-! A duality identity with all infinite sums justified absolutely. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


abbrev Table := Index → ℝ
def rect (m : Index) := range (m.1+1) ×ˢ range (m.2+1)
def push (E : Experiment) (v : Table) (m : Index) :=
  ∑ n ∈ rect m, matrix E m n * v n

theorem matrix_zero (E : Experiment) {m n : Index} (h : n ∉ rect m) :
    matrix E m n = 0 := by
  simp only [rect,mem_product,Finset.mem_range] at h
  apply integral_eq_zero_of_ae
  filter_upwards with p
  change coef m n p = 0
  by_cases he : n.1 < m.1+1
  · rw [coef,B_lt _ (show m.2 < n.2 by omega),mul_zero]
  · rw [coef,Thin.C,B_lt _ (show m.1+2 < n.1+2 by omega),zero_mul]

theorem push_sum (E : Experiment) (v : Table) (m : Index) :
    HasSum (fun n => matrix E m n * v n) (push E v m) :=
  hasSum_sum_of_ne_finset_zero fun _ h => by rw [matrix_zero E h,zero_mul]

theorem push_mean (E : Experiment) (v : Table) (m : Index) :
    Mean E.law (Thin.kernel (m.1+1) (m.2+1) (fun i j => v (i,j)) m.1 m.2)
      (push E v m) := by
  refine (Mean.finite_sum (rect m) fun n _ => (coef_mean E m n).mul (v n)).congr ?_
  intro p
  rw [rect,sum_product,sum_comm]
  simp only [coef,Thin.kernel,mul_sum,mul_assoc,mul_comm]

theorem push_bound (E : Experiment) {v : Table} (hv : ∀ n, |v n| ≤ 1) (m : Index) :
    |push E v m| ≤ 1 := by
  rw [← (push_mean E v m).eq]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with p
  rw [Real.norm_eq_abs,Thin.kernel]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (B_sum (pre p) m.2).le)
  refine sum_le_sum fun k _ => ?_
  have h := B_nn (Ioc_subset_Icc_self (pre_ok p)) m.2 k
  rw [abs_mul,abs_of_nonneg h]
  apply mul_le_of_le_one_right h
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (C_sum (post_ok p) (Nat.lt_succ_self m.1)))
  refine sum_le_sum fun i _ => ?_
  have he : 0 ≤ Thin.C (post p) m.1 i := B_nn (post_ok p) _ _
  rw [abs_mul,abs_of_nonneg he]
  exact mul_le_of_le_one_right he (hv _)

theorem rem_nn (E : Experiment) (m : Index) : 0 ≤ E.remaining m :=
  mul_nonneg (weight_pos _).le (E.deficit_nn _ _)

variable {E : Experiment} {P : Process}
    (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack)

theorem rem_summable (E : Experiment) {v : Table} (hv : ∀ n, |v n| ≤ 1) :
    Summable fun m => E.remaining m * v m :=
  E.loss_series.summable.of_norm_bounded fun m => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rem_nn _ _)]
    exact mul_le_of_le_one_right (rem_nn _ _) (hv _)

theorem adjoint (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack)
    {v : Table} (hv : ∀ n, |v n| ≤ 1) :
    HasSum (fun m => E.remaining m * push E v m)
      (∑' n, (update h hp).remaining n * v n) := by
  let f (z : Index × Index) := matrix E z.2 z.1 * E.remaining z.2
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (matrix_nn E _ _)
      (rem_nn E _))).mpr
    refine ⟨fun n => (column h hp n).summable,?_⟩
    simp_rw [(column h hp _).tsum_eq]
    exact (update h hp).loss_series.summable
  let a (z : Index × Index) := f z * v z.1
  have ha : Summable a := hf.of_norm_bounded fun z => by
    have hh : 0 ≤ f z := mul_nonneg (matrix_nn E _ _) (rem_nn _ _)
    unfold a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh (hv _)
  have he := ha.hasSum.prod_fiberwise (g := fun n => (update h hp).remaining n * v n)
    (fun n => (column h hp n).mul_right _)
  rw [he.tsum_eq]
  refine (((Equiv.prodComm _ _).hasSum_iff).mpr ha.hasSum).prod_fiberwise ?_
  intro m
  exact ((push_sum E v m).mul_left (E.remaining m)).congr_fun fun n => by
    simp only [Function.comp_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,a,f]
    ring

end ThreeSat.Extremum
