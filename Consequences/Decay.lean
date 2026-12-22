module
public import Manuscript.Limits
import all Manuscript.Limits
@[expose] public section


/-! Above the threshold, satisfiability is exponentially rare under
both sampling conventions. Conditioning the auxiliary model on three
different variables per clause costs only a bounded factor. -/
open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open OAI.FixedClauseThreshold.Computability
open OAI.DilutedSpinGlass ThreeSat.Finite
open scoped Classical Topology NNReal
noncomputable section

namespace Random3SAT

variable {m : ℕ → ℕ} {c r δ : ℝ}

theorem scaled_le_near {n k : ℕ} (hn : 6 ≤ n)
    (hk : (k:ℝ) ≤ (c+1)*n) (hd : 0 ≤ δ) :
    exp (-6*(c+1)) * probability n k ≤ nearProbability n k δ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : exp (-2*(3/n)) ≤ properFraction n 3 := by
    have hu := properFraction_lower (show 0 < n by omega) (show 3 ≤ n by omega)
    rw [show repeatPairs 3 = 3 by
      norm_num [repeatPairs,show Nat.choose 3 2 = 3 by decide]] at hu
    refine le_trans (exp_neg_two_le_one_sub (by positivity) ?_) hu
    rw [div_le_iff₀ hn']
    have hh : (6:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb : exp (-6*(c+1)) ≤ properFraction n 3 ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he k)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    field_simp
    linarith only [hk]
  rw [probability_eq]
  refine le_trans (mul_le_mul_of_nonneg_right hb (properSATProbability_nonneg _ _ _)) ?_
  refine le_trans (proper_scaled_le_auxiliaryProbability (by omega) (by omega) _) ?_
  rw [auxiliaryProbability_eq_minimum,near_probability_eq, uniformProbability_eq_mean]
  refine uniformMean_mono fun f => ?_
  by_cases h : clauseMinimum f = 0
  · have hh : energy f ≤ δ*n := by rw [energy,h,Nat.cast_zero]; positivity
    rw [if_pos h, if_pos hh]
  rw [if_neg h]
  split <;> norm_num

theorem set_le_twice (hc : Density m c) :
    ∀ᶠ n in atTop, setProbability n (m n) ≤ 2*probability n (m n) := by
  filter_upwards [(collision_limit hc).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_ge_atTop (3:ℕ)] with n hp hn
  let p := uniformProbability (fun f : Fin (m n) → ProperClause n 3 => Function.Injective f)
  have he : 1/2 < p := hp
  rw [set_probability_eq, set_eq_distinct hn, distinctSATProbability, probability_eq]
  have h := uniformProbability_mono
    (p:=fun f : Fin (m n) → ProperClause n 3 => Satisfiable f ∧ Function.Injective f)
    (q:=fun f => Satisfiable f) (fun _ a => a.1)
  have hu : 0 < p := by linarith only [he]
  refine (div_le_iff₀ hu).mpr (h.trans ?_)
  change properSATProbability n 3 (m n) ≤ 2*properSATProbability n 3 (m n)*p
  nlinarith only [mul_nonneg (properSATProbability_nonneg n 3 (m n))
    (sub_nonneg.mpr he.le)]

def ExponentialDecay (m : ℕ → ℕ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
    probability n (m n) < exp (-(ε*n)) ∧ setProbability n (m n) < exp (-(ε*n))

theorem exponential_above (h : Threshold r) (hc : Density m c) (hr : r < c) :
    ExponentialDecay m := by
  obtain ⟨δ,hd,hs⟩ := rare_above h hc hr
  have hδ : 0 < δ/2 := by positivity
  refine ⟨δ/2,hδ,?_⟩
  have hb : ∀ᶠ n : ℕ in atTop, log 2+6*(c+1) ≤ δ/2*n :=
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((log 2+6*(c+1))/(δ/2)))).mono (fun n h =>
        (div_le_iff₀ hδ).mp h |>.trans_eq (mul_comm _ _))
  filter_upwards [hs, hb, set_le_twice hc, hc.below (lt_add_one c),
    eventually_ge_atTop (6:ℕ)] with n hp hL hset hm hn
  have hm' : (m n:ℝ) ≤ (c+1)*n :=
    (Nat.le_floor_iff (mul_nonneg (add_nonneg hc.nonneg zero_le_one) (Nat.cast_nonneg _))).mp hm
  have hh := lt_of_le_of_lt (scaled_le_near hn hm' hd.le) hp
  have hu : 2*probability n (m n) < exp (-(δ/2*n)) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
      ((lt_div_iff₀' (exp_pos _)).mpr hh) (by norm_num : (0:ℝ) < 2))
    rw [← Real.exp_sub, ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_add,
      Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith only [hL]
  refine ⟨lt_of_le_of_lt ?_ hu,hset.trans_lt hu⟩
  rw [probability_eq]
  linarith only [properSATProbability_nonneg n 3 (m n)]

end Random3SAT
end
