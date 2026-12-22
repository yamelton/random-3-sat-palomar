module
public import BypassLow.Fast.Replay
@[expose] public section

open Filter
open scoped Classical Topology
noncomputable section

namespace RandomThreeSAT

/-- A clause chooses three distinct variables and a satisfying sign for each. -/
abbrev Clause (n : ℕ) :=
  Σ s : ↥((Finset.univ : Finset (Fin n)).powersetCard 3), ↥s.val → Bool

/-- Some assignment satisfies at least one literal in every clause. -/
def Sat {n m : ℕ} (f : Fin m → Clause n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j, ∃ i : ↥(f j).1.val, σ i.val = (f j).2 i

/-- Fraction of satisfiable ordered formulas among independent uniform draws with replacement. -/
def probability (n m : ℕ) : ℝ :=
  (Fintype.card {f : Fin m → Clause n // Sat f} : ℝ) / (8 * (n.choose 3 : ℝ))^m

/-- At any fixed nonnegative density strictly below the threshold, satisfiability tends to one. At any fixed density strictly above it, satisfiability tends to zero. -/
def Threshold (r : ℝ) : Prop :=
  0 < r ∧
  (∀ c : ℝ, 0 ≤ c → c < r →
    Tendsto (fun n : ℕ => probability n ⌊c * n⌋₊) atTop (𝓝 1)) ∧
  (∀ c : ℝ, r < c →
    Tendsto (fun n : ℕ => probability n ⌊c * n⌋₊) atTop (𝓝 0))

/-- The random 3-SAT threshold exists and lies in the indicated closed interval. -/
theorem threshold_interval :
    ∃ α : ℝ, α ∈ Set.Icc (4.26678429402444381060675 : ℝ) 4.26678429402444381061325 ∧
      Threshold α :=
  ⟨Random3SAT.Published.alpha, Random3SAT.Verified.threshold_interval,
    Random3SAT.Verified.theorem_1_1.2.1⟩

#print axioms threshold_interval

end RandomThreeSAT
