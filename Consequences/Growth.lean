module
public import Consequences.Transfer
import all Consequences.Transfer
public import Consequences.Decay
import all Consequences.Decay
@[expose] public section


/-! A random extra clause leaves a fixed assignment intact with
probability 7/8. If satisfiability is likely after adding a linear
number of clauses, the original formula has many solutions. -/
open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open scoped Classical Topology
noncomputable section

namespace Random3SAT

variable {m : ℕ → ℕ} {u c r : ℝ}

theorem Count.extra_limit {a : ℝ} (h : u < a * log (8/7)) :
    Tendsto (fun n : ℕ => exp (u*n) * (7/8:ℝ)^⌊a*n⌋₊) atTop (𝓝 0) := by
  let L := log (8/7)
  have hl : 0 < L := log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => exp ((u-a*L)*n + L)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => exp ((u-a*L)*n)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (sub_neg.mpr h))
    simpa only [Real.exp_add,zero_mul] using hg.mul_const (exp L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun n => by positivity) (fun n => ?_)
  have he : (7/8:ℝ) = exp (-L) := by
    rw [exp_neg,show L = log (8/7) by rfl,exp_log (by norm_num : (0:ℝ) < 8/7)]
    norm_num
  rw [he,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (a*n)).le hl.le]

theorem many_iid (h : Threshold r) (hc : Density m c) (hl : c < r)
    (hu : u < (r-c)*log (8/7)) :
    Tendsto (fun n => manyProbability n (m n) u) atTop (𝓝 1) := by
  have hp : 0 < log ((8:ℝ)/7) := log_pos (by norm_num)
  obtain ⟨a,ha,ha'⟩ := exists_between
    (max_lt (sub_pos.mpr hl) ((div_lt_iff₀ hp).mpr hu))
  have ha_nn : 0 ≤ a := (le_max_left _ _).trans ha.le
  let d := fun n : ℕ => ⌊a*n⌋₊
  have hd : Density d a :=
    (tendsto_nat_floor_mul_div_atTop ha_nn).comp tendsto_natCast_atTop_atTop
  have ht : Density (fun n => m n + d n) (c+a) := by
    unfold Density
    simp only [Nat.cast_add,add_div]
    exact Tendsto.add hc hd
  have h₁ := (sampling_of_threshold h _ _ ht).1 (by linarith only [ha'])
  have h₂ := Count.extra_limit ((div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ha))
  have hb := h₁.1.sub h₂
  rw [sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_
    (Eventually.of_forall fun n => by rw [Count.iid_eq]; exact uniformProbability_le_one _)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  exact sub_le_iff_le_add.mpr (Count.many_bound hn _ _ _)

def ExponentialCount (m : ℕ → ℕ) (u : ℝ) :=
  Tendsto (fun n => manyProbability n (m n) u) atTop (𝓝 1) ∧
  Tendsto (fun n => manySetProbability n (m n) u) atTop (𝓝 1)

theorem many_below (h : Threshold r) (hc : Density m c) (hl : c < r)
    (hu : u < (r-c)*log (8/7)) : ExponentialCount m u :=
  let ht := many_iid h hc hl hu
  ⟨ht, Count.without_replacement hc ht⟩

def ExponentialTransition (r : ℝ) :=
  ∀ (m : ℕ → ℕ) (c : ℝ), Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 c) →
    (c < r → ∀ u : ℝ, u < (r-c)*log (8/7) → ExponentialCount m u) ∧
    (r < c → ExponentialDecay m)

theorem exponential_of_threshold (h : Threshold r) : ExponentialTransition r :=
  fun _ _ hc => ⟨fun hl _ hu => many_below h hc hl hu, exponential_above h hc⟩

end Random3SAT
end
