module
public import Manuscript.Sampling
import all Manuscript.Sampling
public import Manuscript.Energy
import all Manuscript.Energy
@[expose] public section


/-! Probability limits for the auxiliary model and the subexponential
criterion in the manuscript. -/

open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open OAI.FixedClauseThreshold.Computability
open scoped Classical Topology
noncomputable section

namespace Random3SAT

variable {m : ℕ → ℕ} {a c r : ℝ}

theorem near_limit (h : Threshold r) (hc : Density m c) (hle : c ≤ r) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => nearProbability n (m n) δ) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - relaxedFixedMinimum n (m n) / n / δ) atTop (𝓝 1) := by
    simpa only [zero_div,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((mean_vanishes h hc hle).div_const δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun n => by rw [near_probability_eq]; exact uniformProbability_le_one _)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hp
  haveI : NeZero n := NeZero.of_pos hp
  have hn : (0:ℝ) < n := by exact_mod_cast hp
  rw [sub_le_comm,le_div_iff₀ hd,le_div_iff₀ hn]
  linarith only [markov n (m n) δ]

theorem energy_of_threshold (h : Threshold r) : EnergyTransition r :=
  fun _ _ hc => ⟨fun hle _ hd => near_limit h hc hle hd, rare_above h hc⟩

theorem subexponential_iff (h : Threshold r) (ha : 0 ≤ a) : Subexponential a ↔ a ≤ r := by
  constructor
  · intro hs
    rw [((threshold_iff _).mp h).unique limit_isThreshold]
    exact hs.lower
  intro hl δ hd N
  have hm : Density (fun n => ⌊a*n⌋₊) a :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have hu := near_limit h hm hl hd
  have he : exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he' : ∀ᶠ n : ℕ in atTop, exp (-(δ*n)) ≤ nearProbability n ⌊a*n⌋₊ δ := by
    filter_upwards [hu.eventually (Ioi_mem_nhds he),eventually_ge_atTop (1:ℕ)] with n hn hp
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hp
    exact (Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right hd.le hh))).trans
      (show exp (-δ) ≤ nearProbability n ⌊a*n⌋₊ δ from hn.le)
  obtain ⟨n,h₀,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_ge_atTop N).and ((density_close hm hd).and he'))).exists
  rw [near_probability_eq] at h₃
  exact ⟨n,_,NeZero.of_pos h₀,h₁,h₂,h₃⟩

theorem cheap_iff (h : Threshold r) (ha : 0 ≤ a) : CheapPlanting a ↔ a ≤ r := by
  refine ⟨fun h' => ?_,fun hl => ((subexponential_iff h ha).mpr hl).cheap⟩
  rw [((threshold_iff _).mp h).unique limit_isThreshold]
  exact h'.lower

end Random3SAT
