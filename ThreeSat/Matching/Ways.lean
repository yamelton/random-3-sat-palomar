module
public import ThreeSat.Matching.Vertex
import all ThreeSat.Matching.Vertex
public import ThreeSat.Matching.Edge
import all ThreeSat.Matching.Edge
@[expose] public section


/-! Falling-factorial algebra for constrained matchings. -/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*} [Fintype ι]

def fact (l : ι → ℕ) := ∏ i, (l i).factorial

theorem fact_pos (l : ι → ℕ) : 0 < fact l := prod_pos fun _ _ => Nat.factorial_pos _

theorem ways_split {k l : ι → ℕ} (h : k ≤ l) (n : ι → ℕ) :
    ways (n - k) (l - k) * ways n k = ways n l := by
  rw [ways,ways,ways,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Nat.descFactorial_mul_descFactorial (h i)

theorem ways_extend (n k j : ι → ℕ) :
    ways (n - k) j * ways n k = ways n (k + j) := by
  have H := ways_split (show k ≤ k + j from le_self_add) n
  rwa [add_tsub_cancel_left] at H

theorem ways_fact {k l : ι → ℕ} (h : k ≤ l) : fact (l - k) * ways l k = fact l := by
  rw [fact,ways,fact,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Nat.factorial_mul_descFactorial (h i)

theorem ways_pos {k l : ι → ℕ} (h : k ≤ l) : 0 < ways l k :=
  prod_pos fun i _ => Nat.descFactorial_pos.mpr (h i)

theorem ways_unit (k : ι → ℕ) (j : ι) : ways k (unitCount j) = k j := by
  rw [ways,prod_eq_single j]
  · simp [unitCount]
  · intro i _ h
    simp [unitCount,Ne.symm h]
  · simp

theorem ways_cut {j u m : ι → ℕ} (s : ι → ℕ) (hj : j ≤ u) (hm : j ≤ m) :
    ways s (m-j) * ways (s+u) u = ways ((s+u)-m) (u-j) * ways (s+u) m := by
  have he : u + (m-j) = m + (u-j) := by
    funext i
    have h₁ : j i ≤ u i := hj i
    have h₂ : j i ≤ m i := hm i
    simp only [Pi.add_apply,Pi.sub_apply]
    omega
  have H := ways_extend (s+u) u (m-j)
  rw [add_tsub_cancel_right,he] at H
  exact H.trans (ways_extend _ _ _).symm

theorem batch_count (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β) (m : ι → ℕ) :
    (batch a b s t m).card * fact m = ways (hist a s) m * ways (hist b t) m := by
  rw [batch_card,fact,ways,ways,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => size_count _ _ _

theorem batch_unit (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β) (m : ι → ℕ) (i : ι) :
    (batch a b s t (m + unitCount i)).card * (m i + 1) =
    (batch a b s t m).card * ((hist a s i - m i) * (hist b t i - m i)) := by
  have he : fact m * (m i + 1) = fact (m + unitCount i) := by
    have H := ways_fact (show unitCount i ≤ m + unitCount i from le_add_self)
    rw [add_tsub_cancel_right,ways_unit,Pi.add_apply,unitCount,if_pos rfl] at H
    exact H
  have hc (z : ι → ℕ) : (z i - m i) * ways z m = ways z (m + unitCount i) := by
    simpa only [ways_unit,Pi.sub_apply] using ways_extend z m (unitCount i)
  apply Nat.eq_of_mul_eq_mul_right (fact_pos m)
  rw [mul_assoc,mul_comm (m i + 1),he,batch_count,← hc,← hc,mul_right_comm _ _ (fact m),
    batch_count]
  ring

end ThreeSat.Matching
