module
public import Joint.Transfer
import all Joint.Transfer
@[expose] public section


/-! A constant bound for both likelihood ratios suffices at every
finite limiting density. The constants stay outside the limit. -/
open Filter Real ThreeSat OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open scoped Classical Topology
noncomputable section

namespace Random3SAT.Joint

variable {m : ℕ → ℕ} {c r : ℝ}

theorem fractions (hc : Density m c) :
    ∀ᶠ n in atTop, exp (-6*(c+1)) ≤ properFraction n 3 ^ m n ∧
      1/2 < distinct n (m n) := by
  filter_upwards [hc.below (lt_add_one c),eventually_ge_atTop (6:ℕ),
    (collision_limit hc).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with n hk hn h
  refine ⟨?_,h⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : exp (-2*(3/n)) ≤ properFraction n 3 := by
    have hu := properFraction_lower (show 0 < n by omega) (show 3 ≤ n by omega)
    rw [show repeatPairs 3 = 3 by
      norm_num [repeatPairs,show Nat.choose 3 2 = 3 by decide]] at hu
    refine le_trans (exp_neg_two_le_one_sub (by positivity) ?_) hu
    rw [div_le_iff₀ hn']
    have hh : (6:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm : (m n:ℝ) ≤ (c+1)*n :=
    (Nat.le_floor_iff (mul_nonneg (add_nonneg hc.nonneg zero_le_one) (Nat.cast_nonneg _))).mp hk
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he (m n))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  field_simp
  linarith only [hm]

theorem spaces (hc : Density m c) :
    ∀ᶠ n in atTop, Nonempty (Independent n (m n)) ∧ Nonempty (Unordered n (m n)) := by
  filter_upwards [fractions hc] with n h
  have hp := lt_trans (by norm_num : (0:ℝ) < 1/2) h.2
  rw [← distinct_ratio] at hp
  constructor
  · apply Fintype.card_pos_iff.mp
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hp
  · apply Fintype.card_pos_iff.mp
    by_contra! hz
    simp [Fintype.card_prod,Nat.eq_zero_of_le_zero hz] at hp

def lossFactor (c : ℝ) : ℝ := exp (-6*(c+1))/2

theorem loss_pos (c : ℝ) : 0 < lossFactor c := half_pos (exp_pos _)

theorem compare (hc : Density m c) :
    ∀ᶠ n in atTop, ∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x) →
      lossFactor c * uniformMean (g ∘ @violations n (m n)) ≤
        uniformMean (g ∘ @clauseMinimum n (m n)) ∧
      lossFactor c * uniformMean (g ∘ @setViolations n (m n)) ≤
        uniformMean (g ∘ @clauseMinimum n (m n)) := by
  filter_upwards [fractions hc] with n h
  intro g hg
  have hp := iid_le_raw n (m n) g hg
  have hu := sets_le_iid n (m n) g hg
  have h₁ := uniformMean_nonneg (f:=g ∘ @violations n (m n)) (fun _ => hg _)
  have h₂ := uniformMean_nonneg (f:=g ∘ @setViolations n (m n)) (fun _ => hg _)
  have he := (mul_le_mul_of_nonneg_right h.1 h₁).trans hp
  constructor
  · exact (mul_le_mul_of_nonneg_right (half_le_self (exp_pos _).le) h₁).trans he
  · rw [lossFactor,show exp (-6*(c+1))/2 = exp (-6*(c+1))*(1/2) by ring,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h.2.le h₂).trans hu)
      (exp_pos _).le).trans he

theorem mean_limits (hr : Threshold r) (hc : Density m c) (hle : c ≤ r) :
    Tendsto (fun n => meanPerVariable (@violations n (m n)) n) atTop (𝓝 0) ∧
    Tendsto (fun n => meanPerVariable (@setViolations n (m n)) n) atTop (𝓝 0) := by
  have hl := (mean_vanishes hr hc hle).div_const (lossFactor c)
  rw [zero_div] at hl
  have hp := compare hc
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => div_nonneg
        (uniformMean_nonneg (f:=fun F => (violations F:ℝ)) (fun _ => Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) ?_
    filter_upwards [hp] with n h
    rw [le_div_iff₀' (loss_pos c),meanPerVariable,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h (fun v => (v:ℝ)) Nat.cast_nonneg).1 (Nat.cast_nonneg _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => div_nonneg
        (uniformMean_nonneg (f:=fun F => (setViolations F:ℝ)) (fun _ => Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) ?_
    filter_upwards [hp] with n h
    rw [le_div_iff₀' (loss_pos c),meanPerVariable,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h (fun v => (v:ℝ)) Nat.cast_nonneg).2 (Nat.cast_nonneg _)

theorem markov_limit {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (V : ∀ n, Ω n → ℕ)
    (h : Tendsto (fun n => meanPerVariable (V n) n) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => frequency (V n) (fun v => ε*n < v)) atTop (𝓝 0) := by
  have hu := h.div_const ε
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => uniformProbability_nonneg (fun x => ε*n < V n x)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  change uniformProbability (fun x => ε*n < V n x) ≤
    uniformMean (fun x => (V n x:ℝ)) / n / ε
  rw [le_div_iff₀ he,le_div_iff₀ hp, mul_assoc, mul_comm,uniformProbability_eq_mean,
    ← uniformMean_const_mul]
  apply uniformMean_mono
  intro x
  split_ifs with h
  · exact (mul_one _).trans_le h.le
  · simp

end Random3SAT.Joint
