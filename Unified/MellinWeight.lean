module
public import Unified.SpectralOrigin
import all Unified.SpectralOrigin
@[expose] public section


/-! A multiplicative envelope for the site expectation. The prior can
approach one and the posterior can put mass on a conflict. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause

def W (p : Square) := 1 + invSurv p
def gauge (z : Pair) := W z.1 * W z.2
theorem W_one (p : Square) : 1 ≤ W p :=
  le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr p.1.property.2))
theorem W_pos (p : Square) : 0 < W p := lt_of_lt_of_le zero_lt_one (W_one _)
theorem gauge_pos (z : Pair) : 0 < gauge z := mul_pos (W_pos _) (W_pos _)
@[fun_prop] theorem W_m : Measurable W := measurable_const.add invSurv_m
@[fun_prop] theorem gauge_m : Measurable gauge :=
  (W_m.comp measurable_fst).mul (W_m.comp measurable_snd)
@[fun_prop] theorem merge_m : Measurable (Function.uncurry merge) :=
  (glue_m.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
  (glue_m.comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)))
theorem merge_z (z : Pair) : Measurable (merge z) :=
  (glue_m.comp (measurable_const.prodMk measurable_fst)).prodMk
    (glue_m.comp (measurable_const.prodMk measurable_snd))

theorem glue_comm (p q : Square) : glue (p,q) = glue (q,p) := by
  ext <;> simp [glue,flipPair,flipUnit,pairProduct,mul_comm]
theorem glue_assoc (p q r : Square) : glue (glue (p,q),r) = glue (p,glue (q,r)) := by
  ext <;> simp [glue,flipPair,flipUnit,pairProduct,mul_assoc]
theorem merge_comm (z w : Pair) : merge z w = merge w z :=
  Prod.ext (glue_comm _ _) (glue_comm _ _)
theorem merge_assoc (z w u : Pair) : merge (merge z w) u = merge z (merge w u) :=
  Prod.ext (glue_assoc _ _ _) (glue_assoc _ _ _)
theorem merge_zero (z : Pair) : merge z 0 = z := Prod.ext (glue_zero _) (glue_zero _)

theorem W_glue (p q : Square) : W (glue (p,q)) ≤ W p * W q := by
  have e : invSurv (glue (p,q)) = invSurv p * invSurv q := by
    simp [invSurv,glue,flipPair,flipUnit,pairProduct,mul_inv,mul_comm]
  have hp := W_one p
  have hq := W_one q
  unfold W at *
  rw [e]; linarith
theorem gauge_merge (z w : Pair) : gauge (merge z w) ≤ gauge z * gauge w := by
  unfold gauge merge
  exact (mul_le_mul (W_glue _ _) (W_glue _ _) (W_pos _).le
    (mul_pos (W_pos _) (W_pos _)).le).trans_eq (by ring)
theorem gauge_swap (z : Pair) : gauge z.swap = gauge z := mul_comm _ _

structure Controlled (f : Pair → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f z| ≤ K * gauge z

theorem Controlled.integrable {f : Pair → ℝ} (h : Controlled f)
    {μ : Measure Pair} (hg : Integrable gauge μ) : Integrable f μ := by
  obtain ⟨K,_,hk⟩ := h.bound
  exact (hg.const_mul K).mono' h.meas.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa using hk z)

theorem Controlled.sub {f g : Pair → ℝ} (h : Controlled f) (j : Controlled g) :
    Controlled (fun z => f z - g z) := by
  obtain ⟨K,hk,ek⟩ := h.bound
  obtain ⟨L,hl,el⟩ := j.bound
  refine ⟨h.meas.sub j.meas,K+L,add_nonneg hk hl,fun z => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (ek z) (el z))

theorem gauge_row {Q : Law} (h : PriorSurvival Q) (d i j : ℕ) :
    Integrable gauge (pairLaw d Q i j) :=
  ((integrable_const 1).add (inverse_row h d i).1).mul_prod
    ((integrable_const 1).add (inverse_row h d j).1)

theorem abs_entropy {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |x * Real.log x| ≤ 1 := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h]
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos h.le hx.2))]
  have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at e
  linarith

theorem site_controlled : Controlled site := by
  refine ⟨by unfold site bracket; fun_prop, 2,by norm_num,fun z => ?_⟩
  have h (s : Square) : Z s ∈ Icc (0:ℝ) 1 :=
    ⟨Z_pos _,sub_le_self _ (mul_nonneg s.1.property.1 s.2.property.1)⟩
  let a := Z (pri z)
  have he : a ∈ Icc (0:ℝ) 1 := h _
  rcases he.1.eq_or_lt with hx|hx
  · change |bracket a _| ≤ _
    simp only [bracket,← hx,div_zero,Real.log_zero,sub_zero,abs_zero]
    exact mul_nonneg (by norm_num) (gauge_pos _).le
  have hg : a⁻¹ ≤ gauge z := by
    by_cases hz : (z.1.1:ℝ) < 1
    · have hp : 1 - (z.1.1:ℝ) ≤ a :=
        sub_le_sub_left (mul_le_of_le_one_right z.1.1.property.1 z.2.1.property.2) _
      have ha : a⁻¹ ≤ W z.1 := (inv_anti₀ (sub_pos.mpr hz) hp).trans
        (le_add_of_nonneg_left zero_le_one)
      exact ha.trans (le_mul_of_one_le_right (W_pos _).le (W_one _))
    · have hp := le_antisymm z.1.1.property.2 (le_of_not_gt hz)
      have ee : a = 1 - (z.2.1:ℝ) := by simp [a,Z,pri,hp]
      have ha : a⁻¹ ≤ W z.2 := by rw [ee]; exact le_add_of_nonneg_left zero_le_one
      exact ha.trans (le_mul_of_one_le_left (W_pos _).le (W_one _))
  change |bracket a (Z (post z))| ≤ _
  unfold bracket
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos hx,abs_of_nonpos (Real.log_nonpos hx.le he.2),← Real.log_inv,two_mul]
  exact add_le_add ((div_le_div_of_nonneg_right (abs_entropy (h _)) hx.le).trans
    (by simpa using hg)) ((Real.log_le_sub_one_of_pos (inv_pos.mpr hx)).trans
    ((sub_le_self _ zero_le_one).trans hg))

end Stationarity.PoissonMix
