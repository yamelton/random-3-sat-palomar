module
public import Unified.InversionProofLow
import all Unified.InversionProofLow
@[expose] public section


/-! Transform at mode zero, expressed directly in the two posterior variables. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

theorem soft_gap : soft (gap a b) = Real.log (a+b) - Real.log b := by
  rw [soft,gap,Real.exp_sub,Real.exp_log ha,Real.exp_log hb,
    ← Real.log_div (add_pos ha hb).ne' hb.ne',add_div,div_self hb.ne']

omit ha in
theorem mid_mul {a : ℝ} : mid a b / Real.exp (gap a b/2) = b := by
  rw [mid,gap,← Real.exp_sub,show (Real.log a + Real.log b)/2 -
    (Real.log a - Real.log b)/2 = Real.log b by ring,Real.exp_log hb]

theorem low_value :
    mid a b * (soft (gap a b) / Real.exp (gap a b / 2) +
      soft (-gap a b) / Real.exp (-gap a b / 2)) =
      E (a+b) - E a - E b := by
  have he : -gap a b = gap b a := neg_sub _ _
  have hm : mid b a = mid a b := by simp [mid,add_comm]
  have h := mid_mul (a:=b) ha
  rw [hm] at h
  rw [he,mul_add,mul_div_left_comm,mul_div_left_comm (mid a b),
    mid_mul (a:=a) hb,h,soft_gap ha hb,soft_gap hb ha,add_comm b a]
  unfold E
  ring

theorem low_sum : Integrable (upper a b) low ∧
    (∫ i, upper a b i ∂low) = ↑(E (a+b) - E a - E b) := by
  obtain ⟨hi,he⟩ := primitive_real (gap a b)
  refine weighted_integral (w:=lowWeight) (by unfold lowWeight; fun_prop)
    (fun s => by unfold lowWeight; positivity) (upper_m a b) ?_
    (hi.const_mul (mid a b:ℂ)) ?_
  · refine Eventually.of_forall fun s => ?_
    change ↑(lowWeight s) * (atom (exponentA 0 s) a b - _) = _
    rw [post_phase ha hb]
    simp [cancel,mul_left_comm]
  · rw [integral_const_mul,he,← Complex.ofReal_mul,low_value ha hb]

end Stationarity.PoissonMix.Inversion
