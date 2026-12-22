module
public import ThreeSat.Lower
import all ThreeSat.Lower
public import ThreeSat.Finite.Condition
import all ThreeSat.Finite.Condition
@[expose] public section


/-! The subexponential event criterion in §1 of the manuscript. -/

open Real Filter OAI.FixedClauseThreshold ThreeSat.Finite

namespace ThreeSat

def Subexponential (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n m : ℕ, ∃ _ : NeZero n,
    N ≤ n ∧ |(m : ℝ) - r*n| ≤ δ*n ∧
    exp (-(δ*n)) ≤ uniformProbability (fun F : Instance n m => energy F ≤ δ*n)

theorem Subexponential.cheap {r : ℝ} (h : Subexponential r) : CheapPlanting r := by
  intro δ hδ N
  obtain ⟨n,m,hn,hN,hr,hp⟩ := h δ hδ N
  rw [← mass_uniform] at hp
  have he := (exp_pos _).trans_le hp
  refine ⟨n,m,hn,hN,hr, given _ _ he, ?_, given_bound he fun _ hF => hF⟩
  rw [given_kl]
  simpa only [log_exp, neg_le] using (log_le_log (exp_pos _) hp)

theorem Subexponential.lower {r : ℝ} (h : Subexponential r) : r ≤ limitingCenter 3 :=
  h.cheap.lower

theorem Subexponential.below {r : ℝ} (h : Subexponential r) : SatisfiableBelow r :=
  h.cheap.below

end ThreeSat
