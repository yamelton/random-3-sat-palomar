module
public import ThreeSat.Polarized.Cost
import all ThreeSat.Polarized.Cost
@[expose] public section


/-! Common interface for the finite dual, the height argument and the
Schur bound. Here n denotes i+1, so a dyadic block runs from n=2^k to
n=2^(k+1)-1. -/
open Finset ThreeSat ThreeSat.Stability ThreeSat.Info
noncomputable section

namespace BypassFinite

structure Plan where
  N : ℕ
  J : ℕ
  Y : ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ

def B (j : ℕ) : ℝ := hi (j+1)
def blockWeight (k : ℕ) : ℝ := 1 / (2:ℝ)^(k+1)

def Plan.linear (d : Plan) (W : Experiment) : ℝ :=
  ∑ k ∈ range d.N, ∑ j ∈ range d.J, d.p k * d.q j * W.deficit (2^k-1) j

def Plan.slope (d : Plan) (k j : ℕ) : ℝ :=
  d.Y * d.p k * d.q j / (blockWeight k * B j)

def Plan.charge (d : Plan) (L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range d.J,
    ((∑ k ∈ range d.N, blockWeight k * B j^3 * C k j) +
      (1 / (2:ℝ)^d.N) * (L j-1) * B j^3)

def kappa (L s : ℝ) := 2*L*s^2-4*(L-1)*s
def qzero (L s : ℝ) := 4-4*L+(4*L-4/3)*s-L*s^2

def Witness (L K C s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧
  0 ≤ qzero L s ∧
  0 ≤ qzero L s + 3*L - 8/3 - 2*L*s ∧
  s^2*qzero L s ≤ C ∧
  s^2*qzero L s + K ≤ C + kappa L s

structure Plan.Valid (d : Plan) (L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : Prop where
  ypos : 0 < d.Y
  pnn : ∀ k, k < d.N → 0 ≤ d.p k
  qnn : ∀ j, j < d.J → 0 ≤ d.q j
  bpos : ∀ j, j < d.J → 0 < B j
  level : ∀ j, j < d.J → 1 ≤ L j
  tangent : ∀ k, k < d.N → ∀ j, j < d.J → ∃ s, Witness (L j) (d.slope k j) (C k j) s

def PriceClaim : Prop :=
  ∀ (E : Experiment), E.Calibrated →
  ∀ (d : Plan) (L : ℕ → ℝ) (C : ℕ → ℕ → ℝ), d.Valid L C →
  (∀ j, j < d.J → E.b (j+1) ≤ B j) →
  ∀ (z : ℕ → ℝ), (∀ j, 0 ≤ z j) →
  (∀ j, j < d.J → z j * B j ≤ L j) →
  (∀ j, d.J ≤ j → z j * E.b (j+1) ≤ 1) →
  ∀ (n : ℕ), 2^d.N ≤ n → d.J ≤ n →
    (∑ i ∈ range n, ∑ j ∈ range n,
      Info.weight i * z j * E.warning.deficit i j ^ 2)
      ≤ 4*E.cost - (d.Y * d.linear E.warning - d.charge L C)

end BypassFinite
