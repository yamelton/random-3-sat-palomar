module
public import ThreeSat.PoissonTransfer
import all ThreeSat.PoissonTransfer
public import OAI.Probability.RandomSAT.Main
import all OAI.Probability.RandomSAT.Main
@[expose] public section


/-!
The relaxed fixed-count energy is sublinear at each density below the
proper-clause threshold. We only need a positive lower bound on the relaxed
satisfiability probability, since minima have bounded differences.
-/

open OAI OAI.DilutedSpinGlass OAI.FixedClauseThreshold
open OAI.FixedClauseThreshold.Computability
open Filter Real
noncomputable section

namespace ThreeSat
variable {n m : ℕ}

theorem auxiliary_exp_bound [NeZero n] {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    auxiliaryProbability n 3 m * exp (t * relaxedFixedMinimum n m) ≤ exp (m*t^2) := by
  have h := bounded_differences_mgf (FiniteLaw.uniform : FiniteLaw (RelaxedClause n))
    (@energy n m) energy_oneChange ht ht1
  simp only [iid_uniform, uniform_expect] at h
  rw [auxiliaryProbability_eq_minimum, ← uniformMean_mul_const]
  refine le_trans (uniformMean_mono ?_) h
  intro cs
  split_ifs with he
  · simp only [one_mul, energy, he, Nat.cast_zero, sub_zero]
    exact le_rfl
  · simp only [zero_mul]
    exact (exp_pos _).le

theorem auxiliary_energy_bound [NeZero n] {p t : ℝ} (hp : 0 < p)
    (h : p ≤ auxiliaryProbability n 3 m) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t * relaxedFixedMinimum n m ≤ m * t^2 - log p := by
  have h' := (mul_le_mul_of_nonneg_right h (exp_pos (t * relaxedFixedMinimum n m)).le).trans
    (auxiliary_exp_bound ht ht1)
  have he := log_le_log (mul_pos hp (exp_pos _)) h'
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp, log_exp] at he
  linarith

theorem auxiliary_floor_lower {r : ℝ} (hr : 0 ≤ r) (hc : r < limitingCenter 3) :
    ∀ᶠ n : ℕ in atTop, transferLower 3 ≤ auxiliaryProbability n 3 ⌊r * n⌋₊ := by
  have hl : Tendsto (fun n : ℕ => center n 3 - densityWindow n 3) atTop
      (nhds (limitingCenter 3)) := by
    simpa only [sub_zero] using
      (center_tendsto 3 (by decide)).sub (densityWindow_tendsto 3 (by decide))
  filter_upwards [hl.eventually (lt_mem_nhds hc),
    (concentrationError_tendsto 3 (by decide)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*repeatPairs 3)),
    eventually_ge_atTop 4] with n hn he hrep h4
  apply auxiliaryProbability_center_lower (by decide) h4 hrep he.le
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [fluctuationWindow_eq_mul hn0]
  have hmul := mul_le_mul_of_nonneg_left hn.le hn'.le
  have hf := Nat.floor_le (mul_nonneg hr hn'.le)
  linarith

theorem energy_subcritical {r : ℝ} (hr : 0 ≤ r) (hc : r < limitingCenter 3) :
    Tendsto (fun n : ℕ => relaxedFixedMinimum n ⌊r*n⌋₊ / n) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n =>
      ha.trans_le (div_nonneg (relaxedFixedMinimum_nonneg _ _) (Nat.cast_nonneg _))
  intro ε hε
  let t := min 1 (ε/(r+2))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : (r+1)*t < ε := by
    have hu : t ≤ ε/(r+2) := min_le_right _ _
    linarith only [ht, (le_div_iff₀ (by positivity : 0 < r+2)).mp hu]
  filter_upwards [auxiliary_floor_lower hr hc, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (-log (transferLower 3)/t^2))] with n h hn hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  letI : NeZero n := ⟨hn.ne'⟩
  have hb := auxiliary_energy_bound (transferLower_pos 3) h ht.le ht1
  have hh := (div_le_iff₀ (sq_pos_of_pos ht)).mp hn'
  have hm := Nat.floor_le (mul_nonneg hr hn0.le)
  refine lt_of_le_of_lt ?_ htε
  rw [div_le_iff₀ hn0]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hb, hh, mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

end ThreeSat
