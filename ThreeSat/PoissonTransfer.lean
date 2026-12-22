module
public import ThreeSat.Formula
import all ThreeSat.Formula
public import OAI.Probability.DilutedSpin.MarkedPoisson
import all OAI.Probability.DilutedSpin.MarkedPoisson
@[expose] public section


/-!
Comparison between a fixed clause count and a Poisson count, and the
passage from finite entropy bounds at sparse sizes to zero liminf energy.
-/

open OAI OAI.DilutedSpinGlass OAI.FixedClauseThreshold
open OAI.FixedClauseThreshold.Computability
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section

namespace ThreeSat
variable {n m : ℕ}

theorem mean_step (n m : ℕ) [NeZero n] :
    relaxedFixedMinimum n m ≤ relaxedFixedMinimum n (m+1) ∧
    relaxedFixedMinimum n (m+1) ≤ relaxedFixedMinimum n m + 1 := by
  unfold relaxedFixedMinimum
  rw [uniformMean_fin_succ (m := m)]
  constructor
  · apply le_trans (le_of_eq (uniformMean_const (α := RelaxedClause n) _).symm)
    apply uniformMean_mono
    intro c
    apply uniformMean_mono
    intro cs
    exact_mod_cast (clauseMinimum_cons_bounds cs c).1
  · apply le_trans _ (le_of_eq (uniformMean_const (α := RelaxedClause n) _))
    apply uniformMean_mono
    intro c
    rw [← uniformMean_const (α := Instance n m) 1, ← uniformMean_add]
    apply uniformMean_mono
    intro cs
    exact_mod_cast (clauseMinimum_cons_bounds cs c).2

theorem mean_lipschitz (n m k : ℕ) [NeZero n] :
    relaxedFixedMinimum n k ≤ relaxedFixedMinimum n m + |(k : ℝ)-m| := by
  have up : Monotone (relaxedFixedMinimum n) :=
    monotone_nat_of_le_succ (fun j => (mean_step n j).1)
  have dn : Antitone (fun j => relaxedFixedMinimum n j - (j : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [Nat.cast_succ]
    linarith [(mean_step n j).2]
  rcases le_total k m with h | h
  · exact (up h).trans (le_add_of_nonneg_right (abs_nonneg _))
  · have hh := dn h
    dsimp at hh
    linarith [le_abs_self ((k : ℝ) - m)]

theorem count_deviation (x : ℝ) {a : ℝ} (ha : 0 < a) :
    |x| ≤ a + x^2/a := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith [sq_nonneg (|x|-a), sq_abs x, mul_nonneg (abs_nonneg x) ha.le]

theorem integrable_sq_deviation (r : ℝ≥0) :
    Integrable (fun k : ℕ => ((k : ℝ)-r)^2) (poissonMeasure r) := by
  have h := ((poisson_integrable_count_sq r).sub
    ((poisson_integrable_count r).const_mul (2*(r : ℝ)))).add
    (integrable_const ((r : ℝ)^2))
  convert h using 1
  ext k
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- All sizes are finite here, and a relaxed clause has at most unit cost. -/
theorem poisson_comparison [NeZero n] (m : ℕ) (r : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    relaxedPoissonMinimum n r ≤
      relaxedFixedMinimum n m + |(m : ℝ)-(r : ℝ)*n| + a + (r : ℝ)*n/a := by
  let b := relaxedFixedMinimum n m + |(m : ℝ)-(r : ℝ)*n| + a
  have hi : Integrable (fun k => relaxedFixedMinimum n k) (poissonMeasure (r*n)) := by
    apply poisson_integrable_linear _ (A := 0) (B := 1)
    intro k
    simpa only [abs_of_nonneg (relaxedFixedMinimum_nonneg n k), zero_add, one_mul] using
      relaxedFixedMinimum_le n k
  have hj := (integrable_sq_deviation (r*n)).div_const a
  unfold relaxedPoissonMinimum
  calc
    _ ≤ ∫ k : ℕ, b + ((k : ℝ) - (↑(r*n : ℝ≥0) : ℝ))^2 / a ∂poissonMeasure (r*n) := by
      apply integral_mono hi ((integrable_const b).add hj)
      intro k
      apply (mean_lipschitz n m k).trans
      have h := abs_sub_le (k : ℝ) ((r : ℝ)*n) (m : ℝ)
      rw [abs_sub_comm ((r : ℝ)*n) (m : ℝ)] at h
      dsimp [b]
      push_cast
      linarith only [h, count_deviation ((k : ℝ) - (r : ℝ)*n) ha]
    _ = _ := by
      rw [integral_add (integrable_const b) hj, integral_const, probReal_univ, one_smul,
        integral_div, poisson_variance]
      simp only [b, NNReal.coe_mul, NNReal.coe_natCast]

/-- Explicit choices of the small parameters for the change of law. -/
theorem cheap_fixed_bound [NeZero n] (r : ℝ≥0) (P : FiniteLaw (Instance n m))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hm : |(m : ℝ)-(r : ℝ)*n| ≤ t^2*n)
    (hcost : KL P FiniteLaw.uniform ≤ t^2*n) (hsol : P.expect energy ≤ t^2*n) :
    relaxedFixedMinimum n m ≤ ((r : ℝ)+3)*t*n := by
  have ht2 : t^2 ≤ t := by nlinarith
  have htn := mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hmn : (m : ℝ) ≤ ((r : ℝ)+1)*n := by
    linarith [(abs_le.mp hm).2, mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have he := energy_transfer P ht.le ht1
  apply le_of_mul_le_mul_left _ ht
  linarith only [he, hcost, mul_le_mul_of_nonneg_left (hsol.trans htn) ht.le,
    mul_le_mul_of_nonneg_right hmn (sq_nonneg t)]

theorem cheap_poisson_bound [NeZero n] (r : ℝ≥0) (P : FiniteLaw (Instance n m))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hm : |(m : ℝ)-(r : ℝ)*n| ≤ t^2*n)
    (hcost : KL P FiniteLaw.uniform ≤ t^2*n) (hsol : P.expect energy ≤ t^2*n)
    (hn : (r : ℝ)/t^2 ≤ n) :
    relaxedPoissonMinimum n r ≤ ((r : ℝ)+6)*t*n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have htn := mul_pos ht hn0
  have he := cheap_fixed_bound r P ht ht1 hm hcost hsol
  have hm' := hm.trans (mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) hn0.le)
  have hh : (r : ℝ)*n/(t*n) ≤ t*n := by
    rw [div_le_iff₀ htn]
    have h := (div_le_iff₀ (sq_pos_of_pos ht)).mp hn
    linarith only [mul_le_mul_of_nonneg_right h hn0.le]
  exact (poisson_comparison m r htn).trans (by linarith)

theorem CheapPlanting.small_energy {r : ℝ≥0} (h : CheapPlanting r)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ relaxedPoissonMinimum n r / n < ε := by
  let t := min 1 (ε/((r : ℝ)+7))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : ((r : ℝ)+6)*t < ε := by
    have hu : t ≤ ε/((r : ℝ)+7) := min_le_right _ _
    linarith only [ht, (le_div_iff₀ (by positivity : 0 < (r : ℝ)+7)).mp hu]
  obtain ⟨K, hK⟩ := exists_nat_gt ((r : ℝ)/t^2)
  obtain ⟨n, m, hn, hN, hm, P, hcost, hsol⟩ := h (t^2) (sq_pos_of_pos ht) (max K N)
  have hn0 := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (max_le_iff.mp hN).1
  have hb := cheap_poisson_bound r P ht ht1 hm hcost hsol (hK.le.trans hKn)
  exact ⟨n, (max_le_iff.mp hN).2, hn0,
    (div_lt_iff₀ hn').mpr (lt_of_le_of_lt hb (mul_lt_mul_of_pos_right htε hn'))⟩

end ThreeSat
