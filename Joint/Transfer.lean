module
public import Joint.Encoding
import all Joint.Encoding
@[expose] public section


/-! Any nonnegative function of the minimum cost transfers between
the three uniform experiments, with the exact conditioning factors. -/
open Filter Finset ThreeSat OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open scoped Classical Topology
noncomputable section

namespace Random3SAT.Joint

variable {α β τ : Type} [Fintype α] [Fintype β] [Fintype τ]

theorem injective_mean {e : α → β} (inj : Function.Injective e)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((Fintype.card α:ℝ) / Fintype.card β) * uniformMean (fun a => f (e a)) ≤ uniformMean f := by
  by_cases ha : (Fintype.card α:ℝ) = 0
  · rw [ha,zero_div,zero_mul]
    exact uniformMean_nonneg hf
  have he : (∑ a, f (e a)) ≤ ∑ b, f b := by
    rw [← sum_image (f:=f) (s:=univ) (g:=e) inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hf b)
  refine le_trans ?_ (div_le_div_of_nonneg_right he (Nat.cast_nonneg (Fintype.card β)))
  unfold uniformMean
  rw [div_mul_div_comm,mul_comm (Fintype.card β:ℝ),mul_div_mul_left _ _ ha]

theorem tagged_mean [Nonempty τ] {e : α × τ → β} (inj : Function.Injective e)
    (V : α → ℕ) (W : β → ℕ) (same : ∀ a t, W (e (a,t)) = V a)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ((Fintype.card (α × τ):ℝ) / Fintype.card β) * uniformMean (g ∘ V) ≤ uniformMean (g ∘ W) := by
  have h := injective_mean inj (g ∘ W) (fun _ => hg _)
  rw [uniformMean_prod] at h
  simp only [Function.comp_apply,same,uniformMean_const] at h
  exact h

theorem clause_card (n : ℕ) : Fintype.card (Clause n) = n.choose 3 * 2^3 :=
  (Fintype.card_congr (properClauseEquiv n 3).symm).trans (card_properClause n 3)

theorem power_ratio (n m : ℕ) :
    (Fintype.card (Independent n m × Tags m):ℝ) / Fintype.card (Raw n m) =
      (properFraction n 3)^m := by
  rw [raw_card]
  have h : (Fintype.card (Independent n m × Tags m):ℝ) =
      (((n.descFactorial 3:ℝ) * 2^3)^m) := by
    simp only [Independent,Tags,Orders,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_perm,Fintype.card_fin,clause_card,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    ring
  rw [h,pow_mul,← div_pow, mul_pow, mul_comm ((n.descFactorial 3):ℝ),
    mul_div_mul_left _ _ (by norm_num : (2:ℝ)^3 ≠ 0)]
  rfl

def distinct (n m : ℕ) : ℝ :=
  uniformProbability (fun F : Fin m → ProperClause n 3 => Function.Injective F)

theorem distinct_ratio (n m : ℕ) :
    (Fintype.card (Unordered n m × Orders m):ℝ) / Fintype.card (Independent n m) =
      distinct n m := by
  rw [distinct,Distinct.injective_prob,Nat.descFactorial_eq_factorial_mul_choose,card_properClause]
  simp only [Unordered,Independent,Orders,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_fin,Fintype.card_finset_len,clause_card,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem iid_le_raw (n m : ℕ) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    properFraction n 3 ^ m * uniformMean (g ∘ @violations n m) ≤
      uniformMean (g ∘ @clauseMinimum n m) := by
  rw [← power_ratio]
  exact tagged_mean toRaw_inj violations clauseMinimum raw_minimum g hg

theorem sets_le_iid (n m : ℕ) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    distinct n m * uniformMean (g ∘ @setViolations n m) ≤
      uniformMean (g ∘ @violations n m) := by
  rw [← distinct_ratio]
  exact tagged_mean listSet_inj setViolations violations list_minimum g hg

end Random3SAT.Joint
