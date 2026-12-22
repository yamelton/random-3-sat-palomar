module
public import CertifiedDecision
public import SurveyLink.Stationary
import all SurveyLink.Stationary
public meta import SurveyLink.Stationary
public import ThreeSat.Stability.Cap
import all ThreeSat.Stability.Cap
public meta import ThreeSat.Stability.Cap
@[expose] public section


/-! The selected law satisfies all the moment inputs for the two stability
certificates. No numerical approximation to the fixed point is used here. -/

open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Stability
open scoped NNReal

noncomputable section

namespace ThreeSat.Link

private def inclusion : Bool :=
  match panelFaces 3 33 with
  | none => false
  | some (d, fs) => decide (d = 10^9) && (List.range 52).all (fun i =>
    let f := panel[i+1]!
    decide (f ∈ fs ∧ f.1 ≤ i+1 ∧ (i+1 ≤ 5 → f.1 = i+1)))

private theorem inclusion_ok : inclusion = true := by record_decision

theorem certified_moments {x : Law} (hx : x ∈ carrier) : MomentBounds (moment x) := by
  intro j hj hu
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have ok := inclusion_ok
  unfold inclusion at ok
  cases h : panelFaces 3 33 with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨d, fs⟩ := p
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl,pass⟩ := ok
    have row := List.all_eq_true.mp pass i (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at row
    obtain ⟨hl,hh⟩ := carrier_faces h hx row.1
    have low (f : Face) : faceLow f (10^9) = (f.2.1:ℚ)/10^9 := by
      change ((f.2.1:ℚ)/↑((10:ℕ)^9)) = _
      push_cast; rfl
    have high (f : Face) : faceHigh f (10^9) = (f.2.2:ℚ)/10^9 := by
      change ((f.2.2:ℚ)/↑((10:ℕ)^9)) = _
      push_cast; rfl
    rw [low] at hl
    rw [high] at hh
    constructor
    · rw [lo]
      split
      next hsmall =>
        rw [row.2.2 hsmall] at hl
        exact hl
      next => simpa only [Rat.cast_zero] using moment_nonneg x (i+1)
    · exact (moment_antitone x row.2.1).trans hh

def background := signLaw rate (productLaw 2 (by decide) survey)

theorem signs_first :
    (∫ U : Factor, (U:ℝ) ∂(background : Measure Factor)) =
    exp (- (rate:ℝ) * (moment survey 1)^2) := by
  have he := factor_power rate (productLaw 2 (by decide) survey) 1
  simp only [pow_one] at he
  rw [background, he]
  have hw : warningPower (productLaw 2 (by decide) survey) 1 =
      1 - moment (productLaw 2 (by decide) survey) 1 := by
    unfold warningPower moment
    simp only [pow_one]
    have h₁ := integrable_monomial (productLaw 2 (by decide) survey) 1
    simp only [pow_one] at h₁
    rw [integral_sub (integrable_const _) h₁]
    simp
  rw [hw, productLaw_moment]
  congr 1
  ring

theorem signs_second :
    (∫ U : Factor, (U:ℝ)^2 ∂(background : Measure Factor)) =
    exp ((rate:ℝ) * ((moment survey 2)^2 - 2*(moment survey 1)^2)) := by
  rw [background, factor_power]
  let w := productLaw 2 (by decide) survey
  have h₁ := integrable_monomial w 1
  simp only [pow_one] at h₁
  have hw : warningPower w 2 = 1 - 2 * moment w 1 + moment w 2 := by
    unfold warningPower moment
    simp only [pow_one]
    simp_rw [sub_sq, one_pow, mul_one]
    rw [integral_add (f := fun p : Message => 1 - 2*(p:ℝ)) ((integrable_const _).sub (h₁.const_mul _)) (integrable_monomial w 2),
      integral_sub (integrable_const _) (h₁.const_mul _), integral_const_mul]
    simp
  rw [hw, productLaw_moment, productLaw_moment]
  congr 1
  ring

theorem rate_narrow : (640017:ℝ)/100000 < rate ∧ (rate:ℝ) < 640018/100000 := by
  obtain ⟨hl, hu⟩ := bracket_rSP
  norm_num [lowerEndpoint, threeSharperDensity] at hl hu
  rw [rate_eq]
  constructor <;> linarith

private theorem powers :
    184087/10^6 ≤ (moment survey 1)^2 ∧ (moment survey 1)^2 ≤ 184382/10^6 ∧
    71269/10^6 ≤ (moment survey 2)^2 ∧ (moment survey 2)^2 ≤ 71644/10^6 := by
  obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := first_two survey_mem
  refine ⟨?_,?_,?_,?_⟩
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 2)
  · exact le_trans (pow_le_pow_left₀ (moment_nonneg _ _) hu 2) (by norm_num)
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl' 2)
  · exact le_trans (pow_le_pow_left₀ (moment_nonneg _ _) hu' 2) (by norm_num)

private theorem exp_first {x : ℝ} (hl : -(11801/10000) ≤ x)
    (hu : x ≤ -(11781/10000)) : exp x ∈ Icc (fl:ℝ) (fu:ℝ) := by
  constructor
  · have h := (abs_le.mp (Real.exp_bound (x := -(1801/10000)) (by norm_num)
      (n := 6) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    refine le_trans ?_ (exp_le_exp.mpr hl)
    rw [show -(11801/10000:ℝ) = -1 + -(1801/10000) by norm_num, exp_add]
    norm_num [fl]
    nlinarith only [h, exp_neg_one_gt_d9,
      mul_nonneg (sub_nonneg.mpr exp_neg_one_gt_d9.le)
        (sub_nonneg.mpr (show (0:ℝ) ≤ exp (-(1801/10000)) from (exp_pos _).le))]
  · have h := (abs_le.mp (Real.exp_bound (x := -(1781/10000)) (by norm_num)
      (n := 6) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    refine le_trans (exp_le_exp.mpr hu) ?_
    rw [show -(11781/10000:ℝ) = -1 + -(1781/10000) by norm_num, exp_add]
    norm_num [fu]
    linarith only [h, mul_le_mul_of_nonneg_right exp_neg_one_lt_d9.le
      (exp_pos (-(1781/10000))).le]

private theorem exp_second {x : ℝ} (hl : -(19041/10000) ≤ x)
    (hu : x ≤ -(18978/10000)) : exp x ∈ Icc (sl:ℝ) (su:ℝ) := by
  constructor
  · have h := (abs_le.mp (Real.exp_bound (x := 959/10000) (by norm_num)
      (n := 6) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    refine le_trans ?_ (exp_le_exp.mpr hl)
    rw [show -(19041/10000:ℝ) = (-1+-1) + 959/10000 by norm_num, exp_add, exp_add, ← sq]
    norm_num [sl]
    have hm := pow_le_pow_left₀ (by norm_num) exp_neg_one_gt_d9.le 2
    linarith only [h, mul_le_mul_of_nonneg_right hm (exp_pos (959/10000)).le]
  · have h := (abs_le.mp (Real.exp_bound (x := 1022/10000) (by norm_num)
      (n := 6) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    refine le_trans (exp_le_exp.mpr hu) ?_
    rw [show -(18978/10000:ℝ) = (-1+-1) + 1022/10000 by norm_num, exp_add, exp_add, ← sq]
    norm_num [su]
    have hm := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le 2
    linarith only [h, mul_le_mul_of_nonneg_right hm (exp_pos (1022/10000)).le]

theorem certified_field :
    FieldBounds (∫ U : Factor, (U:ℝ) ∂(background : Measure Factor))
      (∫ U : Factor, (U:ℝ)^2 ∂(background : Measure Factor)) := by
  rw [signs_first, signs_second]
  obtain ⟨hl,hu⟩ := rate_narrow
  obtain ⟨l,u,l',u'⟩ := powers
  constructor
  · apply exp_first
    · linarith only [mul_le_mul hu.le u (sq_nonneg _) (by norm_num)]
    · linarith only [mul_le_mul hl.le l (by norm_num) rate.coe_nonneg]
  · have le : 296530/10^6 ≤ 2*(moment survey 1)^2 - (moment survey 2)^2 := by linarith
    have ge : 2*(moment survey 1)^2 - (moment survey 2)^2 ≤ 297495/10^6 := by linarith
    apply exp_second
    · linarith only [mul_le_mul hu.le ge (by linarith only [le]) (by norm_num)]
    · linarith only [mul_le_mul hl.le le (by norm_num) rate.coe_nonneg]

end ThreeSat.Link
