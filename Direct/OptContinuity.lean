module
public import Direct.OptMinimum
import all Direct.OptMinimum
@[expose] public section


/-! The site series is continuous on each bounded nonnegative density
interval. Its terms are increasing and the right endpoint is summable. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


variable {ν : Survey} {c d : ℝ}

theorem field_mono (ν : Survey) (hc : 0 ≤ c) (hd : c ≤ d) (k : ℕ) :
    field c ν k ≤ field d ν k := by
  let a := rate (d-c)
  have he : c+2*(a:ℝ)/3 = d := by
    unfold a
    rw [rate_eq (sub_nonneg.mpr hd)]
    ring
  have H := extra_mean hc ν a k
  rw [he] at H
  exact ((sign_mean hc ν k).fst (signs ν a)).mono H (fun p => lift_ge k p.1 p.2)

theorem site_continuous (hc : 0 ≤ c) (hi : Integrable clauseLog (triples ν)) :
    ContinuousOn (fun d => siteCost d ν) (Icc 0 c) := by
  let T (j : ℕ) (d : ℝ) := field d ν (j+1)^2 / (j+1:ℝ)
  have hh (d : ℝ) (hd : 0 ≤ d) : HasSum (fun j => T j d) (siteCost d ν) :=
    site_sum ν hd (site_of_clause hi d).1
  have H : ContinuousOn (fun d => ∑' j, T j d) (Icc 0 c) := by
    refine continuousOn_tsum (fun j => ?_) (hh c hc).summable ?_
    · unfold T field response row signMoment
      fun_prop
    intro j d hd
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold T; positivity)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (field_nonneg ν hd.1 _) (field_mono ν hd.1 hd.2 _) _) (by positivity)
  exact H.congr (fun d hd => (hh d hd.1).tsum_eq.symm)

theorem small_pos (hc : 0 < c) (hu : c < 8/9) (ha : Admissible ν) :
    0 < trialScore c ν := by
  have h := (site_of_clause ha.2 c).2
  rw [rate_eq hc.le] at h
  have he : (3*c/2)^2 < 2*c := by nlinarith
  exact sub_pos.mpr (h.trans_lt (mul_lt_mul_of_pos_right he ha.cost_pos))

theorem earlier_zero (hc : 0 < c) (ha : Admissible ν) (hn : trialScore c ν < 0) :
    ∃ d ∈ Ioo (0:ℝ) c, trialScore d ν = 0 := by
  let a := min (c/2) (1/2)
  have ha₀ : 0 < a := by unfold a; positivity
  have hac : a < c := (min_le_left _ _).trans_lt (by linarith)
  have hap := small_pos ha₀ ((min_le_right _ _).trans_lt (by norm_num)) ha
  have H : ContinuousOn (fun d => trialScore d ν) (Icc a c) :=
    ((continuousOn_const.mul (continuousOn_id' _)).mul continuousOn_const).sub
      ((site_continuous hc.le ha.2).mono (Icc_subset_Icc ha₀.le le_rfl))
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' hac.le H (show (0:ℝ) ∈ _ from ⟨hn.le,hap.le⟩)
  refine ⟨d,⟨ha₀.trans_le hd.1,hd.2.lt_of_ne ?_⟩,he⟩
  rintro rfl
  exact hn.ne he

end Random3SAT.Optimal
