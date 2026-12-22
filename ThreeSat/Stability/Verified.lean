module
public import ThreeSat.Stability.Main
import all ThreeSat.Stability.Main
public import ThreeSat.Stability.Tail
import all ThreeSat.Stability.Tail
@[expose] public section


/-! Verify both stability inequalities. The analytical criterion and
its proof import neither this file nor the numerical tests. -/
open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

namespace Data
variable (P : Data)

theorem J_at_one [P.Bounds] :
    Integrable (fun z => (1-a)*pointJ 1 z) P.joint ∧
    (∫ z, (1-a)*pointJ 1 z ∂P.joint) ≤ P.totalC := by
  apply Mean.series_le
    (fun j => ((P.means_v (j+1)).prod (P.C_mean j)).scale (1-a)) _ _ P.upperC_bound P.upperC_sum
  · intro j z
    exact mul_nonneg (sub_nonneg.mpr a_lt_one.le) (mul_nonneg (pow_nonneg z.1.2.1 _)
      ((legal z.2).C_nonneg j))
  · intro z
    exact (legal z.2).j_sum z.1.property

theorem J_scaled [P.Bounds] {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => (1-a*t)*pointJ t z) P.joint ∧
    β * (∫ z, (1-a*t)*pointJ t z ∂P.joint) ≤ q := by
  have hm := P.means_v 1
  simp only [pow_one] at hm
  obtain ⟨hi,hu⟩ := P.J_at_one
  have hp := ((hm.prod (P.C_mean 0)).scale (1-slope t)).add ((Mean.of_int hi).scale (slope t))
  have hs (z : Joint) : 0 ≤ (1-a*t)*pointJ t z :=
    mul_nonneg (sub_nonneg.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ ht).2.le)
      ((legal z.2).j_nonneg z.1.property ht)
  have he := hp.integrable.mono' (f := fun z => (1-a*t)*pointJ t z)
    (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hs z)]
      exact (legal z.2).j_chord z.1.property ht)
  have hv := (Mean.of_int he).mono hp (fun z => (legal z.2).j_chord z.1.property ht)
  have h₀ := mul_le_mul_of_nonneg_left P.bound_J_zero (sub_nonneg.mpr (slope_range ht).2)
  have h₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hu β_pos.le).trans P.totalC_bound) (slope_range ht).1
  exact ⟨he,by linarith only [mul_le_mul_of_nonneg_left hv β_pos.le, h₀,h₁]⟩

theorem J_bound [P.Bounds] {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (pointJ t) P.joint ∧ β * (∫ z, pointJ t z ∂P.joint) ≤ q*g t := by
  have ha := sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ ht).2
  obtain ⟨hi,he⟩ := P.J_scaled ht
  have hi' := hi.const_mul (1-a*t)⁻¹
  simp only [inv_mul_cancel_left₀ ha.ne'] at hi'
  rw [integral_const_mul] at he
  rw [g, ← mul_div_assoc, mul_one]
  exact ⟨hi', (le_div_iff₀ ha).mpr (by linarith only [he])⟩

end Data

def seriesCorrection (t : ℝ) : ℝ := 27/1000*t^2 + 23/1000*t^3 - 50/1000

theorem seriesCorrection_nonpos {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : seriesCorrection t ≤ 0 := by
  unfold seriesCorrection
  linarith only [pow_le_one₀ ht.1 ht.2.le (n:=2),pow_le_one₀ ht.1 ht.2.le (n:=3)]

theorem adjust_sum (t : ℝ) : HasSum (fun j => (adjust j:ℝ)*t^j) (seriesCorrection t) := by
  have h (k : ℕ) (b : ℚ) :
      HasSum (fun j : ℕ => ((if j = k then b else 0:ℚ):ℝ)*t^j) ((b:ℝ)*t^k) := by
    refine (hasSum_ite_eq k ((b:ℝ)*t^k)).congr_fun ?_
    intro j
    by_cases hj : j = k <;> simp [hj]
  have hw := ((h 2 (27/1000)).add (h 3 (23/1000))).sub (h 0 (50/1000))
  simp only [Rat.cast_div,Rat.cast_ofNat,pow_zero,mul_one] at hw
  apply hw.congr_fun
  intro j
  simp only [adjust,Rat.cast_sub,Rat.cast_add,sub_mul,add_mul]

theorem budget_sum {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => (q*geo j+(adjust j:ℝ))*t^j/β)
      ((q*h t+seriesCorrection t)/β) := by
  apply ((((geo_sum ht).mul_left q).add (adjust_sum t)).div_const β).congr_fun
  intro j
  ring

namespace Data
variable (P : Data)

theorem I_series [P.Bounds] {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (seriesCost t) P.joint ∧
    (∫ z, seriesCost t z ∂P.joint) ≤ (q/β) * h t := by
  have hu : (q*h t+seriesCorrection t)/β ≤ (q/β)*h t := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (add_le_of_nonpos_right (seriesCorrection_nonpos ht)) β_pos.le
  refine And.imp_right (fun he => le_trans he hu) (Mean.series_le
    (fun j => ((P.means_v (j+2)).prod (P.B_mean j)).scale (t^j))
    ?_ (series_rep (Ico_subset_Icc_self ht)) ?_ (budget_sum ht))
  · intro j z
    exact mul_nonneg (pow_nonneg ht.1 _) (mul_nonneg (pow_nonneg z.1.2.1 _)
      ((legal z.2).B_nonneg _))
  · intro j
    rw [le_div_iff₀ β_pos]
    linarith only [mul_le_mul_of_nonneg_right (P.bound_I j) (pow_nonneg ht.1 j)]

theorem swap_preserving : MeasurePreserving swapSigns P.joint P.joint :=
  (MeasurePreserving.id P.ν).prod Measure.measurePreserving_swap

theorem I_bound [P.Bounds] {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (pointI t) P.joint ∧ β * (∫ z, pointI t z ∂P.joint) ≤ q*h t := by
  obtain ⟨hi,hb⟩ := P.I_series ht
  have hu := Ico_subset_Icc_self ht
  have hl' : Integrable (leftCost t ∘ swapSigns) P.joint :=
    hi.mono' ((left_meas t).comp P.swap_preserving.measurable).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (left_nonneg hu _)]
        exact le_add_of_nonneg_right (right_nonneg hu z))
  have hr : Integrable (rightCost t) P.joint :=
    hi.mono' (right_meas t).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (right_nonneg hu _)]
      exact le_add_of_nonneg_left (left_nonneg hu (swapSigns z)))
  have hl := (P.swap_preserving.integrable_comp (left_meas t).aestronglyMeasurable).mp hl'
  have he : (∫ z, leftCost t (swapSigns z) ∂P.joint) = ∫ z, leftCost t z ∂P.joint := by
    have e := integral_map (μ := P.joint) P.swap_preserving.measurable.aemeasurable
      (left_meas t).aestronglyMeasurable
    rw [P.swap_preserving.map_eq] at e
    exact e.symm
  have eq := funext (pointI_eq hu)
  rw [eq,integral_add hl hr]
  unfold seriesCost at hb
  rw [integral_add (f := fun z => leftCost t (swapSigns z)) hl' hr,he,div_mul_eq_mul_div,
    le_div_iff₀ β_pos] at hb
  exact ⟨hl.add hr, by linarith only [hb]⟩

end Data

theorem Data.stable (P : Data) [P.Bounds] {rate : ℝ} (hβ : 2*rate ≤ β)
    (hm : 428/1000 < moment P.ν 1 ∧ moment P.ν 1 < 430/1000) : Stable P rate := by
  refine ⟨hm,?_⟩
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨hi,hb⟩ := P.I_bound ht
  obtain ⟨hj,hc⟩ := P.J_bound ht'
  refine ⟨hi,le_trans (mul_le_mul_of_nonneg_right hβ ?_) hb,hj,
    le_trans (mul_le_mul_of_nonneg_right hβ ?_) hc⟩
  · apply integral_nonneg
    intro z
    rw [pointI_eq ht']
    exact add_nonneg (left_nonneg ht' z) (right_nonneg ht' z)
  · exact integral_nonneg fun z => (legal z.2).j_nonneg z.1.property ht'

end ThreeSat.Stability
