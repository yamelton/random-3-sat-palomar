module
public import ThreeSat.Tree.Mixture
import all ThreeSat.Tree.Mixture
@[expose] public section


/-!
An elementary alternative to differentiating the generating function of the
marked Poisson count. For independent marks the probability of at least one
mark is at most half the sum of the mean count and the probability of exactly
one mark. Erasing a distinguished mark leaves an independent sample.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace ThreeSat.Tree

variable {ι : Type*} [DecidableEq ι]

noncomputable def misses (s : Finset ι) (k : ι → ℝ) :=
  ∏ i ∈ s, (1-k i)

noncomputable def single (s : Finset ι) (k : ι → ℝ) :=
  ∑ i ∈ s, k i * misses (s.erase i) k

theorem single_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (k : ι → ℝ) :
    single (insert i s) k = k i * misses s k + (1-k i) * single s k := by
  rw [single, sum_insert hi, erase_insert hi, single,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hne : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [erase_insert_of_ne hne.symm, misses, prod_insert (by simp [hi]), misses]
  ring

theorem mark_inequalities (s : Finset ι) (k : ι → ℝ) (hk : ∀ i, k i ∈ Icc (0:ℝ) 1) :
    single s k ≤ 1 - misses s k ∧
    2 * (1 - misses s k) ≤ (∑ i ∈ s, k i) + single s k := by
  induction s using Finset.induction_on with
  | empty => simp [single,misses]
  | @insert i s hi ih =>
    rw [single_insert hi,sum_insert hi,
      show misses (insert i s) k = (1-k i)*misses s k from prod_insert hi]
    have h₀ := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hk i).2)
    have h₁ := mul_le_mul_of_nonneg_left ih.1 (hk i).1
    have h₂ : misses s k ≤ 1 := prod_le_one₀ (fun j _ => sub_nonneg.mpr (hk j).2)
      (fun j _ => sub_le_self _ (hk j).1)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (hk i).1
    constructor <;> linarith only [h₀,h₁,ih.2,h₃]

theorem single_fin {n : ℕ} (k : Fin (n+1) → ℝ) :
    single univ k =
      ∑ i, k i * ∏ j : Fin n, (1-k (i.succAbove j)) := by
  apply sum_congr rfl
  intro i _
  congr 1
  let f (j : Fin (n+1)) := if j = i then 1 else 1-k j
  have h : misses (univ.erase i) k = ∏ j, f j := by
    rw [← prod_erase_mul _ f (mem_univ i), show f i = 1 by simp [f],mul_one]
    apply prod_congr rfl
    intro j hj
    exact (if_neg (mem_erase.mp hj).1).symm
  rw [h,i.prod_univ_succAbove]
  simp [f]

theorem mark_union {n : ℕ} (k : Fin (n+1) → ℝ)
    (hk : ∀ i, k i ∈ Icc (0:ℝ) 1) :
    1 - ∏ i, (1-k i) ≤ ∑ i, k i * (1 - (1 - ∏ j : Fin n, (1-k (i.succAbove j))) / 2) := by
  have h := (mark_inequalities univ k hk).2
  rw [single_fin,misses] at h
  have e : (∑ i, k i * (1 - (1 - ∏ j : Fin n, (1-k (i.succAbove j))) / 2)) =
      ((∑ i, k i) + ∑ i, k i * ∏ j : Fin n, (1-k (i.succAbove j)))/2 := by
    rw [← sum_add_distrib,Finset.sum_div]
    exact sum_congr rfl (fun i _ => by ring)
  rw [e]
  linarith only [h]

end ThreeSat.Tree
