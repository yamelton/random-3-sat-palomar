module
public import Manuscript.Statement
import all Manuscript.Statement
@[expose] public section


/-! The two proper formula spaces of Theorem 1.1. In both of them a
clause is a signed set of three distinct variables. Each occurrence
of a repeated clause in an independent list counts separately. -/
open Filter Finset
open scoped Classical Topology
noncomputable section

namespace Random3SAT.Joint

abbrev Independent (n m : ℕ) := Fin m → Clause n

def hit {n : ℕ} (σ : Fin n → Bool) (C : Clause n) : Prop :=
  ∃ i : ↥C.1.val, σ i.val = C.2 i

def minimum {n : ℕ} (cost : (Fin n → Bool) → ℕ) : ℕ :=
  univ.inf' univ_nonempty cost

def violations {n m : ℕ} (F : Independent n m) : ℕ :=
  minimum fun σ => (univ.filter fun j => ¬hit σ (F j)).card

def setViolations {n m : ℕ} (s : Unordered n m) : ℕ :=
  minimum fun σ => (s.val.filter fun C => ¬hit σ C).card

def meanPerVariable {Ω : Type} [Fintype Ω] (V : Ω → ℕ) (n : ℕ) : ℝ :=
  (∑ F, (V F:ℝ)) / Fintype.card Ω / n

def frequency {Ω : Type} [Fintype Ω] (V : Ω → ℕ) (p : ℝ → Prop) : ℝ :=
  (Fintype.card {F : Ω // p (V F)} : ℝ) / Fintype.card Ω

/-- The probability and mean conclusions apply to every sequence of
clause counts of convergent density. Above the threshold the same
positive constant works for both models. -/
def ProperEnergy (r : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (c : ℝ), Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c) →
    (c ≤ r →
      Tendsto (fun n => meanPerVariable (@violations n (m n)) n) atTop (𝓝 0) ∧
      Tendsto (fun n => meanPerVariable (@setViolations n (m n)) n) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => frequency (@violations n (m n)) (fun v => ε*n < v)) atTop (𝓝 0) ∧
        Tendsto (fun n => frequency (@setViolations n (m n)) (fun v => ε*n < v)) atTop (𝓝 0)) ∧
    (r < c → ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun n => frequency (@violations n (m n)) (fun v => δ*n ≤ v)) atTop (𝓝 1) ∧
      Tendsto (fun n => frequency (@setViolations n (m n)) (fun v => δ*n ≤ v)) atTop (𝓝 1))

end Random3SAT.Joint
