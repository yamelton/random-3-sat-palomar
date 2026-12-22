module
public import Direct.RationalSound
import all Direct.RationalSound
public import Direct.RationalRound
import all Direct.RationalRound
@[expose] public section


/-! If every finite test fails, take limits in the exponential, the
clause truncation, the counts, the atom grid and finally the site sum. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

variable {G : Grid} {c : ℚ} {ν : Survey}

theorem finite_bound (hc : 0 < c) (h : ¬∃ w, check c w = true)
    (hv : G.valid) (H : ℕ) :
    siteSum c H G.M ≤ 2*(c:ℝ)*(∑' j, G.entry j) := by
  apply ge_of_tendsto ((G.clause_limit hv).const_mul (2*(c:ℝ)))
  refine Eventually.of_forall fun J => le_of_tendsto (G.site_limit c H) ?_
  refine Eventually.of_forall fun n => ?_
  have hb : G.site c H n ≤ 2*c*G.clause J := by
    by_contra! hlt
    exact h ⟨⟨G,H,J,n⟩, decide_eq_true ⟨hc,hv,hlt⟩⟩
  exact_mod_cast hb

theorem rounded_bound (hc : 0 < c) (h : ¬∃ w, check c w = true)
    (hi : Integrable clauseLog (triples ν)) (H k d : ℕ) :
    siteSum c H (approx ν k d).M ≤ 2*(c:ℝ)*clauseCost ν := by
  have hv := approx_valid ν k d
  refine (finite_bound hc h hv H).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply hasSum_le _ ((approx ν k d).entry_sum hv).hasSum (clause_series ν hi)
  intro j
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Grid.M_nn _ hv _) (approx_dom ν k d _) 3) (by positivity)

theorem partial_bound (hc : 0 < c) (h : ¬∃ w, check c w = true)
    (hi : Integrable clauseLog (triples ν)) (H : ℕ) :
    siteSum c H (moment ν) ≤ 2*(c:ℝ)*clauseCost ν := by
  refine le_of_tendsto (siteSum_limit
    (ThreeSat.Upper.moment_limit (ν : Measure Message)) c H) ?_
  refine Eventually.of_forall fun k => le_of_tendsto (siteSum_limit
    (approx_limit ν k) c H) ?_
  exact Eventually.of_forall fun d => rounded_bound hc h hi H k d

theorem complete (hc : 0 < c) (hi : Integrable clauseLog (triples ν))
    (hneg : trialScore c ν < 0) : ∃ w, check c w = true := by
  by_contra h
  have hn : (0:ℝ) ≤ c := by exact_mod_cast hc.le
  have hr (k : ℕ) : 0 ≤ response c (moment ν) k := by
    rw [← (sign_mean hn ν k).eq]
    exact integral_nonneg (fun x => pow_nonneg (sub_nonneg.mpr x.2.2) _)
  have hu : siteCost c ν ≤ 2*(c:ℝ)*clauseCost ν := by
    refine le_of_tendsto (site_sum ν hn (site_of_clause hi c).1).tendsto_sum_nat ?_
    refine Eventually.of_forall fun H => ?_
    simpa only [siteSum,max_eq_right (hr _)] using partial_bound hc h hi H
  exact hneg.not_ge (sub_nonneg.mpr hu)

end Random3SAT.RationalTest
