module
public import SurveyLink.Near
import all SurveyLink.Near
@[expose] public section


/-! The two errors of the reference-survey lemma in the manuscript. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


open SPA.Global

def err (i : ℕ) :=
  (moment survey i+2*moment ξ i)*(moment survey i-moment ξ i)^2/i

def pairErr (i : ℕ) := (moment survey i^2-moment ξ i^2)^2

def rho := √(∑' j, err (j+1))

theorem err_le (j : ℕ) :
    err (j+1) ≤ 3*(weights j*(moment survey (j+1)-moment ξ (j+1))^2) := by
  have hm : survey ∈ smallClass 3 idx := by rw [carrier_eq]; exact survey_mem
  have h₁ := panel_moment_bound (Or.inl rfl) idx hm j
  have h₂ := panel_moment_bound (Or.inl rfl) idx pivot_trial j
  change _ ≤ panelUpper 3 33 j at h₁ h₂
  rw [err,Nat.cast_succ,weights,panelWeight,show 3-2=1 by decide,pow_one,
    ← mul_div_right_comm,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h₁,h₂]) (sq_nonneg _)) (by positivity)

theorem err_nonneg (j : ℕ) : 0 ≤ err j :=
  div_nonneg (mul_nonneg (add_nonneg (moment_nonneg _ _) (by
    exact mul_nonneg (by norm_num) (moment_nonneg _ _))) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem err_sum : Summable (fun j => err (j+1)) :=
  Summable.of_nonneg_of_le (fun _ => err_nonneg _) err_le (weight_series.mul_left 3).summable

theorem rho_sq : rho^2 = ∑' j, err (j+1) :=
  Real.sq_sqrt (tsum_nonneg (fun _ => err_nonneg _))

theorem rho_bound : rho^2 ≤ 192/10^24 := by
  rw [rho_sq]
  exact (hasSum_le err_le err_sum.hasSum (weight_series.mul_left 3)).trans
    (by linarith only [near_squared])

theorem rho_small : rho < 14/10^12 := by nlinarith only [rho_bound]

theorem pair_le (j : ℕ) : pairErr (j+1) ≤ 4*err (j+1) := by
  have hm : survey ∈ smallClass 3 idx := by rw [carrier_eq]; exact survey_mem
  have h₁ := panel_moment_bound (Or.inl rfl) idx hm j
  have h₂ := panel_moment_bound (Or.inl rfl) idx pivot_trial j
  change _ ≤ panelUpper 3 33 j at h₁ h₂
  have hs : moment survey (j+1)+moment ξ (j+1) ≤ 4/((j:ℝ)+1) := by
    have hu := (le_div_iff₀ (by positivity)).mpr (upper_cap j)
    exact (add_le_add (h₁.trans hu) (h₂.trans hu)).trans (le_of_eq (by ring))
  have hv := moment_nonneg survey (j+1)
  have hw := moment_nonneg ξ (j+1)
  have hd := mul_le_mul hs (show moment survey (j+1)+moment ξ (j+1) ≤
    moment survey (j+1)+2*moment ξ (j+1) by linarith) (add_nonneg hv hw) (by positivity)
  have he := mul_le_mul_of_nonneg_right hd (sq_nonneg (moment survey (j+1)-moment ξ (j+1)))
  rw [pairErr,err,Nat.cast_succ,sq_sub_sq,mul_pow]
  convert he using 1 <;> ring

theorem pair_series : Summable fun j => pairErr (j+1) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) pair_le (err_sum.mul_left 4)

theorem pair_bound : (∑' j, pairErr (j+1)) ≤ 4*rho^2 := by
  rw [rho_sq]
  exact hasSum_le pair_le pair_series.hasSum (err_sum.hasSum.mul_left 4)

theorem reference_lemma :
    |rSP-426678429402444381061/10^20| < 4/10^21 ∧ rho^2 < 1/10^20 ∧
    √(∑' j, pairErr (j+1)) ≤ 2*rho := by
  refine ⟨sharp.trans_lt (by norm_num),rho_bound.trans_lt (by norm_num),?_⟩
  rw [Real.sqrt_le_iff]
  exact ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),pair_bound.trans (le_of_eq (by ring))⟩

end ThreeSat.Link
