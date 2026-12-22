module
public import Joint.Bounds
import all Joint.Bounds
@[expose] public section


/-! The proper models inherit exponentially small lower tails above
the threshold. At and below the threshold their normalized costs tend
to zero both in probability and in expectation. -/
open Filter Real ThreeSat OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open scoped Classical Topology
noncomputable section

namespace Random3SAT.Joint

variable {m : ℕ → ℕ} {c r : ℝ}

theorem large_cost {Ω : Type} [Fintype Ω] [Nonempty Ω] (V : Ω → ℕ)
    (a : ℝ) :
    1 - uniformMean ((fun v : ℕ => if (v:ℝ) ≤ a then (1:ℝ) else 0) ∘ V) ≤
      frequency V (fun v => a ≤ v) := by
  change 1 - uniformMean (fun F => if (V F:ℝ) ≤ a then (1:ℝ) else 0) ≤
    uniformProbability (fun F => a ≤ (V F:ℝ))
  rw [← uniformProbability_eq_mean,← uniformProbability_not]
  exact uniformProbability_mono fun _ h => (lt_of_not_ge h).le

theorem upper_tail (h : Threshold r) (hc : Density m c) (hr : r < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      1 - exp (-(δ*n)) / lossFactor c ≤ frequency (@violations n (m n)) (fun v => δ*n ≤ v) ∧
      1 - exp (-(δ*n)) / lossFactor c ≤ frequency (@setViolations n (m n)) (fun v => δ*n ≤ v) := by
  obtain ⟨δ,hd,hs⟩ := rare_above h hc hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [hs,compare hc,spaces hc] with n he ht hn
  letI : Nonempty (Independent n (m n)) := hn.1
  letI : Nonempty (Unordered n (m n)) := hn.2
  let g := fun v : ℕ => if (v:ℝ) ≤ δ*n then (1:ℝ) else 0
  rw [near_probability_eq,uniformProbability_eq_mean] at he
  have hh : uniformMean (g ∘ @clauseMinimum n (m n)) < exp (-(δ*n)) := he
  obtain ⟨h₁,h₂⟩ := ht g (fun v => by unfold g; split <;> norm_num)
  exact ⟨(sub_le_sub_left ((le_div_iff₀' (loss_pos c)).mpr (h₁.trans hh.le)) _).trans
      (large_cost _ _),
    (sub_le_sub_left ((le_div_iff₀' (loss_pos c)).mpr (h₂.trans hh.le)) _).trans
      (large_cost _ _)⟩

theorem energy_of_threshold (h : Threshold r) : ProperEnergy r := by
  intro m c hc
  constructor
  · intro hle
    obtain ⟨hl,hu⟩ := mean_limits h hc hle
    refine ⟨hl,hu,fun ε he => ?_⟩
    exact ⟨markov_limit (Ω:=fun n => Independent n (m n)) (fun _ => violations) hl he,
      markov_limit (Ω:=fun n => Unordered n (m n)) (fun _ => setViolations) hu he⟩
  intro hr
  obtain ⟨δ,hd,ht⟩ := upper_tail h hc hr
  have hv : Tendsto (fun n : ℕ => exp (-(δ*n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub (hv.div_const (lossFactor c))
  rw [zero_div,sub_zero] at he
  refine ⟨δ,hd,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
      (ht.mono fun _ a => a.1) (Eventually.of_forall fun _ => uniformProbability_le_one _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
      (ht.mono fun _ a => a.2) (Eventually.of_forall fun _ => uniformProbability_le_one _)

end Random3SAT.Joint
