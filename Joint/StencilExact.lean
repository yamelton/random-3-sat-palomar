module
public import Joint.StencilValue
import all Joint.StencilValue
@[expose] public section


/-! Recover the original stencil identity by comparing polynomials at
64 distinct integer arguments. -/
namespace K3Stencil
open ThreeSat.Stencil Finset Polynomial
noncomputable section

theorem interpolate (k : Fin size) :
    (∑ i ∈ range size, C (point i ^ k.val) * basis i) = C common * X^k.val := by
  refine eq_of_degrees_lt_of_eval_index_eq (range size) point_inj.injOn ?_ ?_ ?_
  · apply lt_of_le_of_lt degree_le_natDegree
    rw [card_range]
    have h : (∑ i ∈ range size, C (point i ^ k.val) * basis i).natDegree ≤ 63 :=
      natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_C_mul_le _ _).trans (limit_degree i hi)
    exact_mod_cast (show (∑ i ∈ range size, C (point i ^ k.val) * basis i).natDegree < size
      from Nat.lt_succ_of_le h)
  · apply lt_of_le_of_lt degree_le_natDegree
    rw [card_range]
    have h : (C common * X^k.val).natDegree < size :=
      lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)) k.isLt
    exact_mod_cast h
  · intro j hj
    rw [eval_finset_sum,sum_eq_single_of_mem j hj]
    · rw [eval_mul,eval_C,diagonal _ hj,eval_mul,eval_C,eval_X_pow,mul_comm]
    intro i _ h
    rw [eval_mul,off_diagonal _ _ hj h,mul_zero]

theorem exact_at (k j : Fin size) :
    ∑ i ∈ range size, entry i j.val * point i ^ k.val =
      if k.val = j.val then common else 0 := by
  have he := congrArg (fun p : ℤ[X] => p.coeff j.val) (interpolate k)
  dsimp only at he
  simp only [finset_sum_coeff,coeff_C_mul_X_pow,eq_comm (a:=j.val)] at he
  refine Eq.trans (sum_congr rfl fun i hi => ?_) he
  rw [coeff_C_mul,coefficient (mem_range.mp hi),mul_comm]

theorem passed : decide (∀ k j : Fin size, ∑ i ∈ range size, entry i j.val * point i ^ k.val =
      if k.val = j.val then common else 0) = true :=
  decide_eq_true exact_at

end
end K3Stencil
