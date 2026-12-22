module
public import Joint.StencilBasis
import all Joint.StencilBasis
@[expose] public section


namespace K3Stencil
open ThreeSat.Stencil Finset Polynomial
noncomputable section

theorem point_inj : Function.Injective point := by
  intro i j h
  unfold point at h
  omega

theorem limit_degree (i : ℕ) (hi : i ∈ range size) : (basis i).natDegree ≤ 63 := by
  have he : factor i i = 1 := if_pos rfl
  unfold basis
  rw [← prod_erase _ he]
  apply le_trans natDegree_mul_le
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  have hs : ((range size).erase i).card = 63 := by
    rw [card_erase_of_mem hi,card_range]; rfl
  calc
    _ ≤ ∑ _ ∈ (range size).erase i, 1 := by
      exact sum_le_sum fun j hj => by
        rw [factor,if_neg (Ne.symm (mem_erase.mp hj).1),natDegree_X_sub_C]
    _ = _ := by simp [hs]

theorem off_diagonal (i j : ℕ) (hj : j ∈ range size) (h : i ≠ j) :
    (basis i).eval (point j) = 0 := by
  rw [basis,eval_mul,eval_prod]
  rw [prod_eq_zero hj (by simp [factor,h]),mul_zero]

theorem first_product (i : ℕ) :
    (∏ j ∈ range (i+1), (factor i j).eval (point i)) = 2^i * (i.factorial:ℤ) := by
  rw [prod_range_succ,show factor i i = 1 from if_pos rfl,eval_one,mul_one,
    ← prod_range_reflect,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  calc
    _ = ∏ j ∈ range i, (2:ℤ)*((j+1:ℕ):ℤ) := by
      refine prod_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [factor,if_neg (show i ≠ i-1-j by omega),eval_sub,eval_X,eval_C]
      unfold point
      omega
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range]

theorem last_product (i n : ℕ) :
    (∏ j ∈ range n, (factor i (i+1+j)).eval (point i)) =
      (-2)^n * (n.factorial:ℤ) := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  calc
    _ = ∏ j ∈ range n, (-2:ℤ)*((j+1:ℕ):ℤ) := by
      refine prod_congr rfl fun j _ => ?_
      rw [factor,if_neg (show i ≠ i+1+j by omega),eval_sub,eval_X,eval_C]
      unfold point
      omega
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range]

theorem diagonal (i : ℕ) (hi : i ∈ range size) : (basis i).eval (point i) = common := by
  have hb : i ≤ 63 := by simpa [size,Nat.lt_succ_iff] using mem_range.mp hi
  rw [basis,eval_mul,eval_C,eval_prod,show size = (i+1) + (63-i) by unfold size; omega,
    prod_range_add,first_product,last_product,leading_eq hb,common,fac_eq]
  have hc : (Nat.choose 63 i:ℤ) * (i.factorial:ℤ) * ((63-i).factorial:ℤ) = (63:ℕ).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have hs : (-1:ℤ)^(63-i) * (-2)^(63-i) = 2^(63-i) := by
    rw [← mul_pow,neg_one_mul,neg_neg]
  calc
    _ = 2^i * ((-1:ℤ)^(63-i) * (-2)^(63-i)) *
        ((Nat.choose 63 i:ℤ) * i.factorial * (63-i).factorial) := by ring
    _ = _ := by rw [hs,hc,←pow_add,Nat.add_sub_of_le hb]

end
end K3Stencil
