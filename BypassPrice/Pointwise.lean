module
public import BypassPrice.Scalar
import all BypassPrice.Scalar
@[expose] public section


/-! Transfer from the scalar dual to moment deficits. The first
columns use the new slope estimate on each block and an elementary
estimate on the tail. The other columns retain the true price bound. -/

open Finset ThreeSat ThreeSat.Stability ThreeSat.Info
noncomputable section
namespace BypassFinite
namespace Dual

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def slack (E : Experiment) (z : ℕ → ℝ) (j i : ℕ) :=
  4 * price (E.b (j+1)) (E.c (i+2) j) - z j * E.warning.deficit i j ^ 2

theorem increasing (W : Experiment) (j : ℕ) : Monotone (fun i => W.deficit i j) := by
  intro i l hi
  refine sub_le_sub le_rfl ?_
  apply (W.c_mean _ _).mono (W.c_mean _ _)
  intro x
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (Xr x).1 (Xr x).2 (by omega)) (pow_nonneg (xr x).1 _)

variable {E : Experiment} {d : Plan} {L z : ℕ → ℝ} {C : ℕ → ℕ → ℝ}

theorem deficit_eq (h : E.Calibrated) (i j : ℕ) :
    E.warning.deficit i j = E.b (j+1)^2 - E.c (i+2) j^2 := by
  rw [Experiment.deficit,Experiment.warning_c,Experiment.warning_c,h]

theorem moment_nn (h : E.Calibrated) (j : ℕ) : 0 ≤ E.b (j+1) :=
  (E.c_range 1 j).1.trans_eq (h j)

theorem slope_nn (v : d.Valid L C) {k j : ℕ} (hk : k < d.N) (hj : j < d.J) :
    0 ≤ d.slope k j * B j := by
  have hb := v.bpos j hj
  have hp := v.pnn k hk
  have hq := v.qnn j hj
  have hy := v.ypos
  unfold Plan.slope blockWeight
  positivity

theorem block_price (h : E.Calibrated) (v : d.Valid L C)
    {k j : ℕ} (hk : k < d.N) (hj : j < d.J) (hb : E.b (j+1) ≤ B j)
    (hz : z j * B j ≤ L j) {i : ℕ} (hi : 2^k-1 ≤ i) :
    d.slope k j * B j * E.warning.deficit (2^k-1) j - B j^3*C k j ≤ slack E z j i := by
  obtain ⟨s,hs⟩ := v.tangent k hk j hj
  have hc : E.c (i+2) j ≤ E.b (j+1) := (E.c_upper (i+1) j).trans_eq (h j)
  have he := residual hs (v.bpos j hj) (E.c_range (i+2) j).1 hc hb (v.level j hj) hz
  rw [← deficit_eq h i j] at he
  exact (sub_le_sub (mul_le_mul_of_nonneg_left
    (increasing E.warning j hi) (slope_nn v hk hj)) le_rfl).trans he

theorem tail_price (h : E.Calibrated) (v : d.Valid L C) {j : ℕ} (hj : j < d.J)
    (hb : E.b (j+1) ≤ B j) (hz : z j * B j ≤ L j) (i : ℕ) :
    -((L j-1) * B j^3) ≤ slack E z j i := by
  have hp := price_nn (moment_nn h j) (E.c_range (i+2) j).1
  have hd : E.warning.deficit i j ≤ B j^2 := by
    rw [deficit_eq h]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (moment_nn h j) hb 2)
  have hs := pow_le_pow_left₀ (E.warning.deficit_nn i j) hd 2
  have h₁ := mul_le_mul_of_nonneg_right hz (sq_nonneg (E.warning.deficit i j))
  have h₂ := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (v.level j hj))
  have h₃ := mul_le_mul_of_nonneg_right hb hp
  have h₄ := Experiment.true_price h i j
  apply (mul_le_mul_iff_right₀ (v.bpos j hj)).mp
  unfold slack
  linarith only [h₁,h₂,h₃,h₄]

theorem other_price (h : E.Calibrated) {j : ℕ}
    (hn : 0 ≤ z j) (hz : z j * E.b (j+1) ≤ 1) (i : ℕ) :
    0 ≤ slack E z j i := by
  have hp := price_nn (moment_nn h j) (E.c_range (i+2) j).1
  have h₁ := mul_le_mul_of_nonneg_right hz hp
  have h₂ := mul_le_mul_of_nonneg_left (Experiment.true_price h i j) hn
  unfold slack
  linarith only [h₁,h₂]

#print axioms block_price
#print axioms tail_price
end Dual
end BypassFinite
