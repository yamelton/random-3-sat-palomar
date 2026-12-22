module
public import Unified.MellinTable
import all Unified.MellinTable
@[expose] public section


/-! Complex powers for one clause. A supporting line with a calibrated
zero-mean correction controls the absolute expectation on every mode. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
variable {α β : ℂ} {Q : Law}

def mode (α β : ℂ) (p : Square) : ℂ :=
  ((↑(1-(p.2:ℝ))) : ℂ)^α * ((↑(1-(p.1:ℝ))) : ℂ)^β

structure Band (α β : ℂ) : Prop where
  post : α.re = 1/2 ∨ 1 ≤ α.re
  prior : -(1/2) ≤ β.re

def exponentA (j : ℕ) (s : ℝ) : ℂ := ((j:ℂ)+1)/2 + ↑s * Complex.I
def exponentB (k : ℕ) (t : ℝ) : ℂ := ((k:ℂ)-1)/2 + ↑t * Complex.I

theorem band_all (j k : ℕ) (s t : ℝ) : Band (exponentA j s) (exponentB k t) := by
  constructor
  · rcases j with _|j
    · left; simp [exponentA]
    · right; simp [exponentA]; linarith [(Nat.cast_nonneg (α:=ℝ) j)]
  · simp [exponentB]; linarith [(Nat.cast_nonneg (α:=ℝ) k)]

@[fun_prop] theorem mode_m (α β : ℂ) : Measurable (mode α β) := by unfold mode; fun_prop

theorem mode_glue (α β : ℂ) (x y : Square) :
    mode α β (glue (x,y)) = mode α β x * mode α β y := by
  simp only [mode,glue,pairProduct,flipPair,flipUnit,sub_sub_cancel,Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg (sub_nonneg.mpr x.2.property.2)
      (sub_nonneg.mpr y.2.property.2),
    Complex.mul_cpow_ofReal_nonneg (sub_nonneg.mpr x.1.property.2)
      (sub_nonneg.mpr y.1.property.2)]
  ring

@[simp] theorem mode_zero (α β : ℂ) : mode α β 0 = 1 := by simp [mode]

theorem Band.pos (h : Band α β) : 0 < α.re := by rcases h.post with h|h <;> linarith

def slope (α : ℂ) : ℝ := if α.re = 1/2 then 1/2 else 1

theorem Band.tangent (h : Band α β) (p : Square) (hp : (p.1:ℝ) < 1) :
    ‖mode α β p‖ ≤ 1 - slope α * (((p.2:ℝ)-p.1) * invSurv p) := by
  have v := sub_nonneg.mpr p.2.property.2
  have u := sub_pos.mpr hp
  have t := sub_le_self (1:ℝ) p.1.property.1
  rw [mode,norm_mul,Complex.norm_cpow_eq_rpow_re_of_nonneg v h.pos.ne',
    Complex.norm_cpow_eq_rpow_re_of_pos u]
  unfold invSurv slope
  split
  next e =>
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge u t h.prior)
      (Real.rpow_nonneg v _)).trans ?_
    rw [e,Real.rpow_neg u.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
      ← Real.sqrt_div v]
    have w := div_nonneg v u.le
    have r : 1 - 1 / 2 * (((p.2:ℝ)-p.1) * (1-(p.1:ℝ))⁻¹) =
        (1 + (1-(p.2:ℝ))/(1-(p.1:ℝ)))/2 := by field_simp; ring
    rw [r]
    nlinarith [sq_nonneg (Real.sqrt ((1-(p.2:ℝ))/(1-(p.1:ℝ)))-1),Real.sq_sqrt w]
  next e =>
    refine (mul_le_mul (Real.rpow_le_self_of_le_one v (sub_le_self _ p.2.property.1)
      (h.post.resolve_left e)) (Real.rpow_le_rpow_of_exponent_ge u t
        (show (-1:ℝ) ≤ β.re by linarith [h.prior])) (Real.rpow_nonneg u.le _) v).trans_eq ?_
    rw [Real.rpow_neg_one]
    field_simp
    ring

theorem Band.envelope (h : Band α β) (p : Square) : ‖mode α β p‖ ≤ W p := by
  rcases p.1.property.2.eq_or_lt with he|hl
  · refine le_trans ?_ (W_one p)
    rw [mode,norm_mul,he, sub_self, Complex.ofReal_zero,
      Complex.norm_cpow_eq_rpow_re_of_nonneg (sub_nonneg.mpr p.2.property.2) h.pos.ne']
    by_cases b : β = 0
    · rw [b,Complex.cpow_zero,norm_one,mul_one]
      exact Real.rpow_le_one (sub_nonneg.mpr p.2.property.2)
        (sub_le_self _ p.2.property.1) h.pos.le
    simp [Complex.zero_cpow b]
  refine (h.tangent p hl).trans ?_
  have hi : 0 ≤ invSurv p := inv_nonneg.mpr (sub_nonneg.mpr p.1.property.2)
  have hlo := mul_le_mul_of_nonneg_right
    (show (-1:ℝ) ≤ (p.2:ℝ)-p.1 by linarith [p.2.property.1]) hi
  unfold W slope
  split <;> linarith

theorem Band.integrable (h : Band α β) (hp : PriorSurvival Q) :
    Integrable (mode α β) (Q : Measure Square) :=
  ((integrable_const 1).add hp.2).mono' (mode_m _ _).aestronglyMeasurable
    (Eventually.of_forall h.envelope)

def factor (d : ℕ) (Q : Law) (α β : ℂ) :=
  (∫ p, mode α β p ∂(warning d Q : Measure Square)).re

theorem Band.bound (h : Band α β) (d : ℕ) (hp : PriorSurvival Q)
    (hc : Calibrated (Q : Measure Square)) : |factor d Q α β| ≤ 1 := by
  have hs : PriorSurvival (warning d Q) := hp.starClause Q (d-1)
  have cw : Calibrated (warning d Q : Measure Square) := starClause_calibrated hc hc _
  have hm : Measurable[priorInfo] (Prod.fst : Square → UnitI) := comap_measurable _
  obtain ⟨hi,he⟩ := affine_cancels cw (g:=invSurv)
    ((measurable_const.sub (measurable_subtype_coe.comp hm)).inv.stronglyMeasurable) hs.2
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_integral_le_of_norm_le ((integrable_const (1:ℝ)).sub (hi.const_mul (slope α)))
    (hs.1.mono h.tangent)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,he]
  simp
end Stationarity.PoissonMix
