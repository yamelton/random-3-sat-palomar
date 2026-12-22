module
public import SurveyLink.Sharp
import all SurveyLink.Sharp
public import ThreeSat.Reference.Variation
import all ThreeSat.Reference.Variation
@[expose] public section


/-! The quantitative distance between the genuine survey at the
selected root and the 64-point dyadic trial. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


open SPA.Global

theorem selected_region : rSP ∈ panelRegion 3 idx := by
  obtain ⟨hl,hu⟩ := bracket_rSP
  norm_num [lowerEndpoint,threeSharperDensity] at hl hu
  change _ ∧ rSP ∈ Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500))
  exact ⟨selected.1,by constructor <;> linarith⟩

theorem rate_distance : momentDistance weights
    (update 3 (by decide) rSP.toNNReal ξ) (update 3 (by decide) pivot.toNNReal ξ) ≤ 2/10^20 := by
  let m := update 3 (by decide) rSP.toNNReal ξ
  let n := update 3 (by decide) pivot.toNNReal ξ
  have hh (i : ℕ) : |moment m i-moment n i| ≤ 1/10^20 := by
    change |Stability.moment (output (fieldsAt rate (warning : Measure Message))) i -
      Stability.moment (output (fieldsAt (countRate 3 pivot.toNNReal) (warning : Measure Message))) i| ≤ _
    rw [center_rate]
    exact (moment_rate _ _ _ i).trans (by linarith only [rate_error])
  have hs := weight_bound.sum.1.hasSum.mul_right (((1:ℝ)/10^20)^2)
  have he (j : ℕ) :
      weights j*(moment m (j+1)-moment n (j+1))^2 ≤ weights j*((1:ℝ)/10^20)^2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hh (j+1)) 2
    rw [sq_abs] at hu
    exact mul_le_mul_of_nonneg_left hu (weight_bound j).1
  have hx := Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_bound j).1
    (sq_nonneg _)) he hs.summable
  rw [momentDistance,Real.sqrt_le_iff]
  exact ⟨by norm_num,(hasSum_le he hx.hasSum hs).trans (by linarith only [weight_bound.sum.2])⟩

theorem survey_contraction :
    momentDistance weights survey (update 3 (by decide) rSP.toNNReal ξ) ≤
      98/100 * momentDistance weights survey ξ := by
  have hm : survey ∈ smallClass 3 idx := by rw [carrier_eq]; exact survey_mem
  have hc := small_panel_contraction (Or.inl rfl) idx selected_region hm pivot_trial
  rw [fixed] at hc
  exact momentDistance_contracts_of_sq _ _ (by norm_num) _ _ _ _ hc

theorem near_trial : momentDistance weights survey ξ ≤ 8/10^12 := by
  have hw (j : ℕ) := (weight_bound j).1
  have a := momentDistance_triangle hw weight_bound.sum.1 survey
    (update 3 (by decide) rSP.toNNReal ξ) ξ
  have b := momentDistance_triangle hw weight_bound.sum.1
    (update 3 (by decide) rSP.toNNReal ξ) (update 3 (by decide) pivot.toNNReal ξ) ξ
  have c : momentDistance weights (update 3 (by decide) pivot.toNNReal ξ) ξ ≤ 15/10^14 := by
    rw [momentDistance,Real.sqrt_le_iff]
    exact ⟨by norm_num,(center_residual weight_bound).trans (by norm_num)⟩
  linarith only [a,b,c,rate_distance,survey_contraction]

theorem near_squared : squaredDistance weights survey ξ ≤ 64/10^24 := by
  have h := near_trial
  rw [momentDistance,Real.sqrt_le_iff] at h
  exact h.2.trans (by norm_num)

theorem weight_series :
    HasSum (fun j => weights j*(moment survey (j+1)-moment ξ (j+1))^2)
      (squaredDistance weights survey ξ) := by
  have hl (x : Law) (i : ℕ) : moment x i ≤ 1 := by
    apply (moment_antitone _ (Nat.zero_le i)).trans
    simp [moment]
  have hs (j : ℕ) : (moment survey (j+1)-moment ξ (j+1))^2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr (by
      constructor <;> linarith only [moment_nonneg survey (j+1),moment_nonneg ξ (j+1),
        hl survey (j+1),hl ξ (j+1)]))
  exact (Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_bound j).1 (sq_nonneg _))
    (fun j => mul_le_of_le_one_right (weight_bound j).1 (hs j)) weight_bound.sum.1).hasSum

end ThreeSat.Link

