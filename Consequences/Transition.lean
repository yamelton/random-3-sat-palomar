module
public import Consequences.Growth
import all Consequences.Growth
public import Manuscript.Analytic
import all Manuscript.Analytic
@[expose] public section


/-! The two strengthened limits characterize the threshold. They
apply, in particular, under the one-law criterion. -/
open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open scoped Classical Topology
noncomputable section

namespace Random3SAT

theorem many_zero (n m : ℕ) : manyProbability n m 0 = probability n m := by
  have he (f : Fin m → Clause n) :
      exp ((0:ℝ)*n) ≤ ((solutions f).card:ℝ) ↔ Sat f := by
    rw [zero_mul,exp_zero]
    have e : (1:ℝ) ≤ ((solutions f).card : ℝ) ↔ 0 < (solutions f).card := by
      exact_mod_cast (show 1 ≤ (solutions f).card ↔ 0 < (solutions f).card from Iff.rfl)
    rw [e,Finset.card_pos]
    simp [Finset.Nonempty,solutions,Sat]
  unfold manyProbability probability
  simp only [he]

theorem exponential_iff {r : ℝ} :
    Threshold r ↔ 0 < r ∧ ExponentialTransition r := by
  refine ⟨fun h => ⟨h.1, exponential_of_threshold h⟩, ?_⟩
  rintro ⟨hr,ht⟩
  have hf (c : ℝ) (hc : 0 ≤ c) : Density (fun n => ⌊c*n⌋₊) c :=
    (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop
  refine ⟨hr,?_,?_⟩
  · intro c hc hcr
    have hg := (ht _ _ (hf c hc)).1 hcr 0
      (mul_pos (sub_pos.mpr hcr) (Real.log_pos (by norm_num)))
    simpa only [many_zero] using hg.1
  intro c hrc
  obtain ⟨δ,hd,hδ⟩ := (ht _ _ (hf c (hr.trans hrc).le)).2 hrc
  have he : Tendsto (fun n : ℕ => exp (-δ*n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · exact Eventually.of_forall fun _ => by rw [probability_eq]; exact properSATProbability_nonneg .. 
  filter_upwards [hδ] with n hn
  rw [neg_mul]
  exact hn.1.le

theorem exponential_criterion {r : ℝ} {ν : Survey}
    (h : GeneralHypotheses r ν) : ExponentialTransition r :=
  exponential_of_threshold (general_criterion r ν h)

end Random3SAT
end

