module
public import ThreeSat.Upper.Interpolation
import all ThreeSat.Upper.Interpolation
public import ThreeSat.PoissonTransfer
import all ThreeSat.PoissonTransfer
@[expose] public section


/-! The clause endpoint of the interpolation. -/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open Real Finset
noncomputable section

namespace ThreeSat.Upper
variable {n m : ℕ}

def total (F : Instance n m) : Cost n :=
  fun s => relaxedViolations s (fun j => (F j).1) (fun j => (F j).2)

theorem opt_total (F : Instance n m) : optimum (total F) = clauseMinimum F := by
  obtain ⟨s, hs⟩ := relaxedMinimum_attained (fun j => (F j).1) (fun j => (F j).2)
  obtain ⟨u, hu⟩ := attained (total F)
  exact le_antisymm ((optimum_le _ s).trans_eq hs)
    ((relaxedMinimum_le _ _ u).trans_eq hu)

theorem total_cons (F : Instance n m) (c : RelaxedClause n) :
    total (Fin.cons c F) = charge (clauseBad (relaxedClauseEquiv n c)) + total F := by
  funext s
  simp only [total, relaxedViolations_eq_sum, Pi.add_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  have he : clauseBad (relaxedClauseEquiv n c) s ↔ ¬relaxedClauseSatisfied s c.1 c.2 := by
    simp [clauseBad, litBad, relaxedClauseEquiv, relaxedClauseSatisfied]
  unfold charge
  rw [he]
  split_ifs <;> simp_all

def shifted (C : Cost n) (m : ℕ) :=
  uniformMean (fun F : Instance n m => (optimum (C + total F) : ℝ))

theorem shifted_zero (m : ℕ) :
    shifted (0 : Cost n) m = relaxedFixedMinimum n m := by
  simp only [shifted, zero_add, opt_total, relaxedFixedMinimum]

theorem shifted_empty (C : Cost n) :
    shifted C 0 = (optimum C : ℝ) := by
  have he (F : Instance n 0) : total F = 0 := by
    funext s
    simp [total, relaxedViolations]
  simp only [shifted, he, add_zero, uniformMean_const]

theorem shifted_succ (C : Cost n) (m : ℕ) :
    shifted C (m+1) =
      uniformMean (fun l : Fin 3 → Lit n => shifted (C + charge (clauseBad l)) m) := by
  rw [← uniformMean_equiv (relaxedClauseEquiv n)]
  unfold shifted
  rw [uniformMean_fin_succ (m := m)]
  simp_rw [total_cons, add_assoc]

/-- At the clause endpoint the random number of inserted clauses is binomial. -/
theorem real_end_shifted [NeZero n] (a : ℝ) (d : ℕ) (C : Cost n) :
    (step FiniteLaw.uniform)^[d] (potential a) (pureCost C) =
      binomialMean (1/3) d (fun m => a * shifted C m) := by
  induction d generalizing C with
  | zero => simp [binomialMean, shifted_empty, pure_potential]
  | succ d ih =>
    rw [Function.iterate_succ_apply', binomialMean]
    rw [step]
    simp only [iid_uniform, uniform_expect, insert_one, ih]
    rw [uniformMean_binomialMean _ _ (fun j l => a * shifted (C + charge (clauseBad l)) j)]
    simp_rw [uniformMean_const_mul, ← shifted_succ]

theorem real_end [NeZero n] (a : ℝ) (d : ℕ) :
    (step FiniteLaw.uniform)^[d] (potential a) (pureCost (0 : Cost n)) =
      a * binomialMean (1/3) d (relaxedFixedMinimum n) := by
  simp_rw [real_end_shifted, shifted_zero, binomialMean_const_mul]

theorem centered_binomial (d : ℕ) (v : ℝ) :
    binomialMean (1/3) d (fun j => ((j : ℝ)-v)^2) =
      2*d/9 + ((d : ℝ)/3-v)^2 := by
  simp_rw [sub_sq, binomialMean_add, binomialMean_sub, binomialMean_mul_const,
    binomialMean_const_mul, binomialMean_const, binomialMean_square, binomialMean_id]
  ring

theorem real_end_bound [NeZero n] (d m : ℕ) (v : ℝ) {b : ℝ} (hb : 0 < b) :
    binomialMean (1/3) d (relaxedFixedMinimum n) ≤
      relaxedFixedMinimum n m + |(m : ℝ)-v| + b + (2*d/9 + ((d : ℝ)/3-v)^2)/b := by
  have h (j : ℕ) (_ : j ≤ d) :
      relaxedFixedMinimum n j ≤
        relaxedFixedMinimum n m + |(m : ℝ)-v| + b + ((j : ℝ)-v)^2 * b⁻¹ := by
    apply (mean_lipschitz n m j).trans
    have hh := abs_sub_le (j : ℝ) v (m : ℝ)
    rw [abs_sub_comm v (m : ℝ)] at hh
    rw [← div_eq_mul_inv]
    linarith only [hh, count_deviation ((j : ℝ)-v) hb]
  have hh := binomialMean_mono (p := 1/3) (by norm_num) (by norm_num) h
  rw [binomialMean_add, binomialMean_const, binomialMean_mul_const,
    centered_binomial, ← div_eq_mul_inv] at hh
  exact hh

end ThreeSat.Upper
