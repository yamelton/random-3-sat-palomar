module
public import Manuscript.Auxiliary
import all Manuscript.Auxiliary
@[expose] public section


/-! Vanishing normalized energy at and below the threshold.
At a strictly subcritical density the auxiliary model has a success
probability bounded below by a positive constant. Conditioning on that
event and using the entropy estimate gives small mean energy. A Lipschitz
bound in the number of clauses then includes the critical density. -/

open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open OAI.FixedClauseThreshold.Computability
open OAI.DilutedSpinGlass ThreeSat.Finite
open scoped Classical Topology NNReal
noncomputable section

namespace Random3SAT

variable {m : ℕ → ℕ} {a c r : ℝ}

theorem auxiliary_lower (hn : 0 ≤ a) (ha : a < limitingCenter 3) :
    ∀ᶠ n : ℕ in atTop, transferLower 3 ≤ uniformProbability
      (fun F : Instance n ⌊a*n⌋₊ => energy F ≤ 0) := by
  have hh : Tendsto (fun n : ℕ => center n 3 - densityWindow n 3) atTop
      (𝓝 (limitingCenter 3)) := by
    simpa only [sub_zero] using
      (center_tendsto 3 (by decide)).sub (densityWindow_tendsto 3 (by decide))
  filter_upwards [hh.eventually (Ioi_mem_nhds ha),
    (concentrationError_tendsto 3 (by decide)).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (6:ℕ)] with n hm hc he
  have h₀ : 0 < n := by omega
  have hr : 2*repeatPairs 3 ≤ n := by
    norm_num [repeatPairs,show Nat.choose 3 2 = 3 by decide]
    exact_mod_cast he
  have hprob := auxiliaryProbability_center_lower (k:=3) (m:=⌊a*n⌋₊) le_rfl
    (by omega : 3+1 ≤ n) hr hc.le (by
      rw [fluctuationWindow_eq_mul h₀]
      have hmul := mul_le_mul_of_nonneg_left (show a ≤ center n 3-densityWindow n 3 from hm.le)
        (Nat.cast_nonneg n)
      linarith only [hmul,Nat.floor_le (mul_nonneg hn (Nat.cast_nonneg n))])
  rw [auxiliaryProbability_eq_minimum] at hprob
  rw [uniformProbability_eq_mean]
  refine hprob.trans_eq (uniformMean_congr ?_)
  intro F
  simp [energy]

theorem mean_subcritical (hn : 0 ≤ a) (ha : a < limitingCenter 3) :
    Tendsto (fun n : ℕ => relaxedFixedMinimum n ⌊a*n⌋₊ / n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (relaxedFixedMinimum_nonneg _ _) (Nat.cast_nonneg _)),?_⟩
  intro ε he
  let t := min 1 (ε/(a+4))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : (a+3)*t < ε := by
    have hu : t ≤ ε/(a+4) := min_le_right _ _
    linarith only [ht,(le_div_iff₀ (by positivity : 0 < a+4)).mp hu]
  have hdiv : Tendsto (fun n : ℕ => -log (transferLower 3)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hf : Density (fun n => ⌊a*n⌋₊) a :=
    (tendsto_nat_floor_mul_div_atTop hn).comp tendsto_natCast_atTop_atTop
  filter_upwards [auxiliary_lower hn ha,density_close hf (sq_pos_of_pos ht),
    hdiv.eventually_lt_const (sq_pos_of_pos ht),eventually_ge_atTop (1:ℕ)] with n hp hm hd h
  haveI : NeZero n := NeZero.of_pos h
  have h₀ : (0:ℝ) < n := by exact_mod_cast h
  rw [← mass_uniform] at hp
  have hx := (transferLower_pos 3).trans_le hp
  have hu := cheap_fixed_bound (n:=n) (m:=⌊a*n⌋₊) ⟨a,hn⟩ (given _ _ hx) ht ht1 hm
    (by
      rw [given_kl]
      exact le_trans (neg_le_neg (log_le_log (transferLower_pos 3) hp))
        ((div_lt_iff₀ h₀).mp hd).le)
    (given_bound hx (fun F hF => hF.trans (by positivity)))
  exact (div_lt_iff₀ h₀).mpr (hu.trans_lt (mul_lt_mul_of_pos_right htε h₀))

/-- No hypothesis about the SAT probability at equality enters the proof. -/
theorem mean_vanishes (h : Threshold r) (hc : Density m c) (hle : c ≤ r) :
    Tendsto (fun n : ℕ => relaxedFixedMinimum n (m n) / n) atTop (𝓝 0) := by
  rw [((threshold_iff _).mp h).unique limit_isThreshold] at hle
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (relaxedFixedMinimum_nonneg _ _) (Nat.cast_nonneg _)),?_⟩
  intro ε he
  let a := max 0 (c - ε/2)
  have hn : 0 ≤ a := le_max_left _ _
  have ha : a < limitingCenter 3 :=
    max_lt (limitingCenter_pos 3 le_rfl) (by linarith only [hle,he])
  have ha' : a ≤ c := max_le hc.nonneg (by linarith only [he])
  have hm : 0 + |c-a| < ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha')]
    linarith only [he,show c-ε/2 ≤ a from le_max_right _ _]
  have hs : Density (fun n => ⌊a*n⌋₊) a :=
    (tendsto_nat_floor_mul_div_atTop hn).comp tendsto_natCast_atTop_atTop
  have ht := (mean_subcritical hn ha).add (Tendsto.abs (Tendsto.sub hc hs))
  filter_upwards [ht.eventually_lt_const hm,eventually_ge_atTop (1:ℕ)] with n hu hp
  haveI : NeZero n := NeZero.of_pos hp
  refine lt_of_le_of_lt ?_ hu
  refine le_trans (div_le_div_of_nonneg_right
    (mean_lipschitz n ⌊a*n⌋₊ (m n)) (Nat.cast_nonneg _)) ?_
  rw [add_div,← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),sub_div]

end Random3SAT
