module
public import ThreeSat.Upper.Poisson
import all ThreeSat.Upper.Poisson
public import ThreeSat.Subcritical
import all ThreeSat.Subcritical
@[expose] public section


/-!
For every finite trial law each truncated site transform is bounded by the
clause correction whenever r lies below the proper 3-SAT threshold.
An arbitrary dominating sequence of moments can be used in that correction.
-/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal
noncomputable section

namespace ThreeSat.Upper
variable {A : Type*} [Fintype A]

theorem finite_trial_slack (T : Trial A) {r : ℝ≥0} (hr : (r : ℝ) < limitingCenter 3)
    {a : ℝ} (ha : 0 ≤ a) (H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    star a r H T.gap ≤ a * δ + 2 * r * T.clauseTerm a := by
  let c := 1 + (r : ℝ)/δ
  have he := energy_subcritical r.coe_nonneg hr
  have ht : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ =>
      a * (relaxedFixedMinimum n ⌊(r : ℝ)*n⌋₊ / n + δ + c/n) + 2*r*T.clauseTerm a)
      atTop (nhds (a * δ + 2 * r * T.clauseTerm a)) := by
    simpa only [zero_add, add_zero] using (((he.add_const δ).add ht).const_mul a).add_const
      (2*(r : ℝ)*T.clauseTerm a)
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  letI : NeZero n := ⟨hn.ne'⟩
  let m := ⌊(r : ℝ)*n⌋₊
  have hm : |(m : ℝ)-(r : ℝ)*n| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity)))]
    have hl := Nat.lt_floor_add_one ((r : ℝ)*n)
    linarith
  have hc := poisson_comparison (n := n) T ha H m r (mul_pos hδ hn')
  rw [mul_div_mul_right _ _ hn'.ne'] at hc
  apply le_of_mul_le_mul_left _ hn'
  change _ ≤ (n : ℝ) * (a * (relaxedFixedMinimum n m / n + δ + c/n) + 2*r*T.clauseTerm a)
  have heq : (n : ℝ) * (relaxedFixedMinimum n m / n + δ + c/n) =
      relaxedFixedMinimum n m + δ*n + c := by field_simp
  rw [mul_add, mul_left_comm (n : ℝ) a, heq]
  unfold c
  linarith only [hc, mul_le_mul_of_nonneg_left hm ha]

theorem finite_trial (T : Trial A) {r : ℝ≥0} (hr : (r : ℝ) < limitingCenter 3)
    {a : ℝ} (ha : 0 ≤ a) (H : ℕ) :
    star a r H T.gap ≤ 2*r*T.clauseTerm a := by
  by_contra! h
  let d := star a r H T.gap - 2*r*T.clauseTerm a
  have hd : 0 < d := sub_pos.mpr h
  have hp : 0 < d/(a+1) := by positivity
  have hh := finite_trial_slack T hr ha H hp
  have he := div_mul_cancel₀ d (by positivity : a+1 ≠ 0)
  unfold d at hp hh he
  linarith only [hp, hh, he]

/-- A moment-series majorant for the trial clause term. -/
theorem clause_majorant (T : Trial A) {a L : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ)
    (hb : ∀ i, T.moment i ≤ b i)
    (hl : HasSum (fun j : ℕ => (b (j+1))^3 / (j+1)) L) :
    T.clauseTerm a ≤ L := by
  apply hasSum_le _ (law_series ha (iid T.law 3) T.product T.product_unit) hl
  intro j
  rw [Trial.product_moment, coeff, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := pow_le_one₀ (att_nonneg ha) (att_lt_one a).le (n := j+1)
  exact (mul_le_of_le_one_left (pow_nonneg (T.moment_nonneg _) _) ht).trans
    (pow_le_pow_left₀ (T.moment_nonneg _) (hb _) 3)

/-- Binomial expansion of the gap moment. -/
theorem trial_gap (T : Trial A) (i : ℕ) :
    T.gap i = row i (fun j => (T.moment j)^2) := by
  unfold Trial.gap
  simp_rw [← row_pow]
  simp only [row, FiniteLaw.expect_sum, FiniteLaw.expect_mul_left, Trial.product_moment]

theorem dominated_trial (T : Trial A) {r : ℝ≥0} (hr : (r : ℝ) < limitingCenter 3)
    {a L : ℝ} (ha : 0 ≤ a) (H : ℕ) (b : ℕ → ℝ) (hb : ∀ j, T.moment j ≤ b j)
    (hl : HasSum (fun j : ℕ => (b (j+1))^3 / (j+1)) L) :
    star a r H (fun i => row i (fun j => (T.moment j)^2)) ≤ 2*r*L := by
  rw [← show T.gap = _ from funext (trial_gap T)]
  exact (finite_trial T hr ha H).trans
    (mul_le_mul_of_nonneg_left (clause_majorant T ha b hb hl) (by positivity))

end ThreeSat.Upper
