module
public import SurveyLink.Score
import all SurveyLink.Score
public import SPAnalysis.DensityDerivative
import all SPAnalysis.DensityDerivative
@[expose] public section


/-! A local upper bound. Any nonzero fixed law of score zero has a
strictly positive density derivative when the input law is held fixed.
Below the threshold, the interpolation inequality would give a local
maximum instead. This argument needs no selection or numerical tests. -/

open Filter MeasureTheory Set SurveyPropagation OAI.FixedClauseThreshold
open scoped NNReal Topology
noncomputable section

namespace ThreeSat.Criterion

theorem upper {r : ℝ} (hr : 0 < r) (ν : Law) (hi : finiteInverse ν)
    (hm : 0 < moment ν 1) (hf : update 3 (by decide) r.toNNReal ν = ν)
    (hz : score 3 (by decide) r.toNNReal ν = 0) : limitingCenter 3 ≤ r := by
  by_contra! hlt
  have hd := fixed_input_derivative 3 (by decide) ν hi r hr hf
  have hmax : IsLocalMax (fun t : ℝ => score 3 (by decide) t.toNNReal ν) r := by
    filter_upwards [Ioo_mem_nhds hr hlt] with t ht
    have hu : (t.toNNReal:ℝ) < limitingCenter 3 := by
      rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2
    exact (Link.subcritical_score_nonpos hu ν hi).trans_eq hz.symm
  have hs := clause_series 3 (by decide) ν hi
  have hp : 0 < clauseSlope 3 (by decide) ν :=
    lt_of_lt_of_le (pow_pos hm 3) ((mean_pow_le_slope _ _ hs.summable).trans hs.tsum_eq.le)
  exact hp.ne' (hmax.hasDerivAt_eq_zero hd)

end ThreeSat.Criterion
