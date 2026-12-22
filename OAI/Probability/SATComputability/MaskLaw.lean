module
public import OAI.Probability.SATComputability.PoissonKilling
import all OAI.Probability.SATComputability.PoissonKilling
public import OAI.Probability.SATComputability.SignLaw
import all OAI.Probability.SATComputability.SignLaw
@[expose] public section


/-!
An elementary alternative proof of the marked Poisson identity for finite masks.
Containment probabilities determine the law of a random subset by downward
induction. For each containment test both constructions give the same generating
function. This avoids any assumption about a compound Poisson law.
-/

namespace OAI.FixedClauseThreshold.Computability
open DilutedSpinGlass MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical
noncomputable section

variable {A X : Type*} [Fintype A] [Nonempty A] [Fintype X]

private def test (S T : Finset X) : ℝ := if S ⊆ T then 1 else 0

private theorem tested (P Q : FiniteLaw (Finset X))
    (h : ∀ S, P.expect (test S) = Q.expect (test S)) : P = Q := by
  apply FiniteLaw.weights_ext
  intro S
  refine Finset.strongDownwardInductionOn (n := Fintype.card X)
    (p := fun S => P.weight S = Q.weight S) S ?_ (card_le_univ _)
  intro U ih _
  have he := h U
  have he' : (∑ T ∈ univ.erase U, P.weight T * test U T) =
      ∑ T ∈ univ.erase U, Q.weight T * test U T := by
    refine sum_congr rfl ?_
    intro T ht
    by_cases h : U ⊆ T
    · have hlt : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨h, (mem_erase.mp ht).1.symm⟩
      rw [ih (card_le_univ _) hlt]
    · simp [test, h]
  unfold FiniteLaw.expect at he
  rw [← add_sum_erase _ _ (mem_univ U), ← add_sum_erase _ (fun T => Q.weight T * test U T)
    (mem_univ U), he'] at he
  simpa [test] using add_right_cancel he

theorem finiteLaw_eq_of_contains (P Q : FiniteLaw (Finset X))
    (h : ∀ S : Finset X, P.expect (fun T => if S ⊆ T then 1 else 0) =
      Q.expect (fun T => if S ⊆ T then 1 else 0)) : P = Q :=
  tested _ _ h

def countsMask (mask : A → Finset X) (counts : A → ℕ) : Finset X :=
  Finset.univ.filter (fun x => ∀ a, counts a = 0 ∨ x ∈ mask a)

private theorem test_prod {ι : Type*} [Fintype ι] (g : ι → Finset X) (S : Finset X) :
    test S (univ.filter fun x => ∀ i, x ∈ g i) = ∏ i, test S (g i) := by
  by_cases h : ∀ i, S ⊆ g i
  · have hs : S ⊆ univ.filter (fun x => ∀ i, x ∈ g i) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _, fun i => h i hx⟩
    simp [test, hs, h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hs : ¬S ⊆ univ.filter (fun x => ∀ i, x ∈ g i) :=
      fun he => hi (fun x hx => (mem_filter.mp (he hx)).2 i)
    rw [prod_eq_zero (mem_univ i) (by simp [test, hi])]
    simp [test, hs]

omit [Nonempty A] in
private theorem counts_prod (mask : A → Finset X) (S : Finset X) (c : A → ℕ) :
    test S (countsMask mask c) = ∏ a, (test S (mask a)) ^ (c a) := by
  let g : A → Finset X := fun a => if c a = 0 then univ else mask a
  have he : countsMask mask c = univ.filter (fun x => ∀ a, x ∈ g a) := by
    ext x
    simp only [countsMask, mem_filter, mem_univ, true_and]
    apply forall_congr'
    intro a
    by_cases ha : c a = 0 <;> simp [g, ha]
  rw [he, test_prod]
  apply prod_congr rfl
  intro a _
  by_cases h : c a = 0
  · simp [g, h, test]
  · by_cases hh : S ⊆ mask a <;> simp [g, h, test, hh, zero_pow h]

private theorem mark_expect (mask : A → Finset X) (S : Finset X) (d : ℕ) :
    (FiniteLaw.uniform : FiniteLaw (Fin d → A)).expect
      (fun a => test S (univ.filter fun x => ∀ j, x ∈ mask (a j))) =
    ((FiniteLaw.uniform : FiniteLaw A).expect (fun a => test S (mask a)))^d := by
  rw [uniformFiniteLaw_pi]
  calc
    _ = (FiniteLaw.pi (fun _ : Fin d => (FiniteLaw.uniform : FiniteLaw A))).expect
         (fun a => ∏ i, test S (mask (a i))) :=
      by
        apply FiniteLaw.expect_congr
        intro a
        convert test_prod (fun j => mask (a j)) S using 1
        apply congrArg (test S)
        ext x
        simp
    _ = _ := by
      rw [FiniteLaw.expect_pi_product (fun _ : Fin d => (FiniteLaw.uniform : FiniteLaw A))
        (fun _ a => test S (mask a))]
      simp

private theorem product_integral (r : ℝ≥0) (g : A → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (∫ c : A → ℕ, ∏ a, (g a)^(c a)
      ∂Measure.pi (fun _ : A => poissonMeasure (r / Fintype.card A))) =
    Real.exp ((r : ℝ)*((FiniteLaw.uniform : FiniteLaw A).expect g - 1)) := by
  rw [integral_fintype_prod_eq_prod (fun a (i : ℕ) => (g a)^i)]
  simp_rw [poisson_power_integral _ (hg _)]
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, FiniteLaw.uniform_expect]
  simp only [NNReal.coe_div, NNReal.coe_natCast, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  congr 1
  field_simp

theorem mask_containment (r : ℝ≥0) (mask : A → Finset X) (S : Finset X) :
    (∫ d : ℕ, (FiniteLaw.uniform : FiniteLaw (Fin d → A)).expect
      (fun a => if S ⊆ univ.filter (fun x => ∀ j, x ∈ mask (a j)) then 1 else 0)
     ∂poissonMeasure r) =
    ∫ c : A → ℕ, (if S ⊆ countsMask mask c then (1 : ℝ) else 0)
      ∂Measure.pi (fun _ : A => poissonMeasure (r / Fintype.card A)) := by
  change (∫ d : ℕ, (FiniteLaw.uniform : FiniteLaw (Fin d → A)).expect
      (fun a => test S (univ.filter fun x => ∀ j, x ∈ mask (a j))) ∂poissonMeasure r) =
    ∫ c : A → ℕ, test S (countsMask mask c)
      ∂Measure.pi (fun _ : A => poissonMeasure (r / Fintype.card A))
  have hg (a : A) : 0 ≤ test S (mask a) := by unfold test; split <;> simp
  simp_rw [mark_expect, counts_prod]
  rw [poisson_power_integral _ (FiniteLaw.expect_nonneg _ hg), product_integral _ _ hg]

end
end OAI.FixedClauseThreshold.Computability
