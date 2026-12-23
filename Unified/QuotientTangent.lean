module
public import Unified.QuotientInsert
import all Unified.QuotientInsert
@[expose] public section


/-!
Deriving the site tangent from fixed-count insertion identities, a two-insertion
kernel and recombination of the endpoints under a single dominating Poisson rate.
This uses the same Poisson calculation as the posterior comparison in Section 8.
-/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval
open Stationarity.PoissonMix

/-- At fixed counts H averages the negative log site normalizer and Y is the
corresponding law of u. The rates have been padded by zero requests to q/2 per
sign. Only the two endpoints and the output at the first one need recombination. -/
structure PairData (u v : Intensity) (y : Literal) (s t : ℝ) where
  q : ℝ
  pos : 0 < q
  H : Table
  Y : ℕ → ℕ → Literal
  empty : H 0 0 = 0
  old : ∀ i j, H (i+1) j = H i j + 2/q * inserted (Y i j) u
  fresh : ∀ i j, H i (j+1) = H i j + 2/q * inserted (Y i j) v
  kernel : Kernel H
  left : s = ∑' n, pmf q n * H n 0
  right : t = ∑' n, pmf q n * H 0 n
  output : ∀ j, moments y.val j = ∑' n, pmf q n * moments (Y n 0).val j

namespace PairData
variable {u v : Intensity} {y : Literal} {s t : ℝ} (D : PairData u v y s t)

theorem growth : Growth D.H := by
  let C := 2/D.q * max (∫ p, L p ∂u.val) (∫ p, L p ∂v.val)
  have hp := D.pos
  have hc : 0 ≤ C := mul_nonneg (by positivity)
    ((inserted_nonneg y u).trans ((inserted_expansion y u).2.trans (le_max_left _ _)))
  have hb (x : Literal) (w : Intensity) (hw : w = u ∨ w = v) :
      |2 / D.q * inserted x w| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (inserted_nonneg x w))]
    refine mul_le_mul_of_nonneg_left ((inserted_expansion x w).2.trans ?_) (by positivity)
    rcases hw with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply Growth.of_linear hc
  intro i j
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simpa [D.empty] using hc
    | succ j ih =>
      rw [D.fresh]
      refine (abs_add_le _ _).trans ((add_le_add ih (hb _ v (Or.inr rfl))).trans ?_)
      push_cast
      exact le_of_eq (by ring)
  | succ i ih =>
    rw [D.old]
    refine (abs_add_le _ _).trans ((add_le_add (ih j) (hb _ u (Or.inl rfl))).trans ?_)
    push_cast
    exact le_of_eq (by ring)

theorem moments_mean (j : ℕ) :
    HasSum (fun n => pmf D.q n * moments (D.Y n 0).val j) (moments y.val j) := by
  have hp := D.pos
  rw [D.output j]
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ (pmf_sum D.q).summable
  · intro n
    exact mul_nonneg (by unfold pmf; positivity)
      (integral_nonneg (fun x => pow_nonneg x.2.1 _))
  · intro n
    apply mul_le_of_le_one_right (by unfold pmf; positivity)
    have hi : Integrable (fun x : I => (x : ℝ)^(j+1)) (D.Y n 0).val :=
      (continuous_subtype_val.pow _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he := integral_mono hi (integrable_const (1 : ℝ))
      (fun x => pow_le_one₀ x.2.1 x.2.2)
    simpa only [integral_const, show (D.Y n 0).val.real univ = 1 by simp, one_smul] using! he

theorem slope : D.q * mean D.q (delta D.H) 0 =
    2 * ∑' j, Dterm (moments u.val) (moments v.val) (moments y.val) j := by
  have he (n : ℕ) :
      D.q * term D.q (delta D.H) n 0 =
        2 * (pmf D.q n * inserted (D.Y n 0) v - pmf D.q n * inserted (D.Y n 0) u) := by
    simp only [term, mix_left, zero_add, delta, D.old n 0, D.fresh n 0]
    have hp := D.pos
    field_simp
    ring
  have h (w : Intensity) := insertion_mean D.pos.le (fun n => D.Y n 0) y D.moments_mean w
  rw [mean, ← tsum_mul_left]
  simp_rw [he]
  rw [tsum_mul_left, ((h v).sub (h u)).tsum_eq, ← (inserted_expansion y v).1.tsum_eq,
    ← (inserted_expansion y u).1.tsum_eq, ← (inserted_expansion y v).1.summable.tsum_sub
      (inserted_expansion y u).1.summable]
  simp only [Dterm, Eterm, mul_sub, sub_div]

include D in
theorem tangent : s + 2 * (∑' j, Dterm (moments u.val) (moments v.val) (moments y.val) j) ≤ t := by
  have hh := (path D.q D.growth).remainder_nonneg
    (D.kernel.spectral D.pos.le D.growth).nonneg
  rw [Stationarity.Curve.taylor] at hh
  change 0 ≤ mean D.q D.H 1 - mean D.q D.H 0 - D.q * mean D.q (delta D.H) 0 at hh
  have h₀ : mean D.q D.H 0 = s := by simp only [mean, term, mix_left, zero_add, D.left]
  have h₁ : mean D.q D.H 1 = t := by simp only [mean, term, mix_right, zero_add, D.right]
  rw [h₀, h₁, D.slope] at hh
  linarith only [hh]

end PairData

/-- It suffices to supply the fixed-count calculation independently for each pair. -/
def siteOfCounts (S : Intensity → ℝ) (a : Intensity → Literal)
    (D : ∀ u v, PairData u v (a u) (S u) (S v)) : Site :=
  ⟨S, a, fun u v => (D u v).tangent⟩

end Unified.Quotient
