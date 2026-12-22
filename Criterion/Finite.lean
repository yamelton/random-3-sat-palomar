module
public import Mathlib
@[expose] public section


/-! A finite rational test for strict upper bounds. Unassigned mass
sits at zero. The test only uses rational and integer arithmetic. -/
open Finset

namespace Random3SAT.RationalTest

structure Grid where
  k : ℕ
  d : ℕ
  count : Fin (k+1) → ℕ

def Grid.valid (G : Grid) : Prop := ∑ i, G.count i ≤ G.d + 1
instance (G : Grid) : Decidable G.valid := inferInstanceAs (Decidable (∑ i, G.count i ≤ G.d + 1))

def Grid.m (G : Grid) (j : ℕ) : ℚ :=
  if j = 0 then 1 else
    ∑ i, (G.count i : ℚ)/(G.d+1) * ((i.val : ℚ)/(G.k+1))^j

def coeff (i j : ℕ) : ℚ := (-1)^j * i.choose j

def Grid.gap (G : Grid) (j : ℕ) : ℚ :=
  ∑ l ∈ range (j+1), coeff j l * (G.m l)^2

/-- A lower approximation to exp(x). -/
def low (n : ℕ) (x : ℚ) : ℚ := (max 0 (1 + x/(n+1)))^(n+1)

/-- A lower approximation to a exp(x) for x ≤ 0. -/
def term (a x : ℚ) (n : ℕ) : ℚ :=
  if 0 ≤ a then a * low n x else a / low n (-x)

def Grid.field (G : Grid) (c : ℚ) (n i : ℕ) : ℚ :=
  max 0 (∑ j ∈ range (i+1), term (coeff i j) (3*c/2*(G.gap j - 1)) n)

def Grid.site (G : Grid) (c : ℚ) (H n : ℕ) : ℚ :=
  ∑ j ∈ range H, G.field c n (j+1)^2 / (j+1)

def Grid.clause (G : Grid) (J : ℕ) : ℚ :=
  (∑ j ∈ range J, G.m (j+1)^3 / (j+1)) + G.m (J+1)^3 * ((G.k+1 : ℚ)/(J+1))

structure Certificate where
  grid : Grid
  H : ℕ
  J : ℕ
  n : ℕ

def check (c : ℚ) (w : Certificate) : Bool :=
  decide (0 < c ∧ w.grid.valid ∧ 2*c*w.grid.clause w.J < w.grid.site c w.H w.n)

end Random3SAT.RationalTest

namespace Random3SAT

def FiniteTests (R : ℝ) : Prop :=
  ∀ c : ℚ, R < (c:ℝ) ↔ ∃ w : RationalTest.Certificate, RationalTest.check c w = true

end Random3SAT
