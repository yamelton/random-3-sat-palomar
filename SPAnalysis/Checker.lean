module
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
public import SPAnalysis.Binomial
import all SPAnalysis.Binomial
public import EndpointAudit.ThreeKernel
import all EndpointAudit.ThreeKernel
@[expose] public section


noncomputable section
open Complex MeasureTheory
open scoped BigOperators

namespace SPA.PairI

def Contains (a : PairI) (z : ℂ) : Prop := a.re.Contains z.re ∧ a.im.Contains z.im

end SPA.PairI

namespace SurveyPropagation.Fourier
open SPA SPA.ThreeBox

theorem signedScale_correct {a : SPA.I} {x : ℝ} (hx : a.Contains x) (s : ℤ) :
    (signedScale a s).Contains (x*s) := by
  unfold signedScale
  split_ifs with hs
  · have h : ((s.toNat:ℕ):ℝ) = s := by exact_mod_cast Int.toNat_of_nonneg hs
    simpa only [h] using SPA.I.contains_scale hx s.toNat
  · have hNat : (s.natAbs:ℤ) = -s := by omega
    have h : ((s.natAbs:ℕ):ℝ) = -s := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun i : ℤ => (i:ℝ)) hNat
    simpa only [h,mul_neg,neg_neg] using SPA.I.contains_neg (SPA.I.contains_scale hx s.natAbs)

theorem nextCoeff_correct (n j h : ℕ) (a : PairI) (v : ℂ) (hv : a.Contains v) :
    (nextCoeff a h n j).Contains ((((h:ℂ)-node n ((j:ℝ)/8))*v)/((h:ℂ)+1)) := by
  let m : ℤ := 8*(h:ℤ)-4*(n:ℤ)
  have hr := SPA.I.contains_overNat (SPA.I.contains_add (signedScale_correct hv.1 m) (SPA.I.contains_scale hv.2 j))
    (show 0 < 8*(h+1) by omega)
  have hi := SPA.I.contains_overNat (SPA.I.contains_sub (signedScale_correct hv.2 m) (SPA.I.contains_scale hv.1 j))
    (show 0 < 8*(h+1) by omega)
  have hd : ((h:ℂ)+1) = (((h:ℝ)+1):ℝ) := by push_cast; rfl
  constructor
  · convert! hr using 1
    rw [hd,Complex.div_ofReal_re]
    simp [node,Complex.mul_re,m]
    field_simp
    ring
  · convert! hi using 1
    rw [hd,Complex.div_ofReal_im]
    simp [node,Complex.mul_im,m]
    field_simp
    ring

/-- Iterate the very same outward-rounded kernel step as in kernelsFor. -/
def gridCoefficient (n j : ℕ) : ℕ → PairI
  | 0 => ⟨SPA.one,SPA.zero⟩
  | h+1 => nextCoeff (gridCoefficient n j h) h n j

theorem gridCoefficient_correct (n j h : ℕ) :
    (gridCoefficient n j h).Contains (coefficient (node n ((j:ℝ)/8)) h) := by
  induction h with
  | zero => exact ⟨by simpa [coefficient,gridCoefficient,SPA.one] using SPA.I.contains_whole 1,
                   by simpa [coefficient,gridCoefficient,SPA.zero] using SPA.I.contains_whole 0⟩
  | succ h ih => exact nextCoeff_correct n j h _ _ ih

/-- The numeric coefficient rows bound the true polynomial part of the
warning transform for arbitrary inputs, at every frequency j/8. -/
theorem real_transform_enclosure (e n j H : ℕ) (x : Law) (hi : finiteInverse x)
    (hb : ((n:ℝ)/2)^2+((j:ℝ)/8)^2 ≤ 2*H*((n:ℝ)/2+1)+1) :
    let t := (j:ℝ)/8
    let E := ‖coefficient (node n t) H‖*((moment x H)^(e+1)/2*
      (inverseMoment x-∑ h ∈ Finset.range (H+1), moment x h))
    let realValue := (∫ r, mark (node n t) r ∂(productLaw (e+2) (by omega) x : Measure Message)).re
    (∑ h ∈ Finset.range (H+1), (gridCoefficient n j h).re.lower * (moment x h)^(e+2)) - E ≤ realValue ∧
    realValue ≤ (∑ h ∈ Finset.range (H+1), (gridCoefficient n j h).re.upper * (moment x h)^(e+2)) + E := by
  dsimp only
  let z := node n ((j:ℝ)/8)
  have bound := finite_transform_error e n H ((j:ℝ)/8) x hi hb
  have reBound := (Complex.abs_re_le_norm _).trans bound
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at reBound
  have nonneg (h : ℕ) : 0 ≤ (moment x h)^(e+2) := pow_nonneg (integral_nonneg (fun r => pow_nonneg r.2.1 h)) _
  have low := Finset.sum_le_sum (s := Finset.range (H+1)) fun h _ =>
    mul_le_mul_of_nonneg_right (gridCoefficient_correct n j h).1.1 (nonneg h)
  have high := Finset.sum_le_sum (s := Finset.range (H+1)) fun h _ =>
    mul_le_mul_of_nonneg_right (gridCoefficient_correct n j h).1.2 (nonneg h)
  obtain ⟨hl,hr⟩ := abs_le.mp reBound
  constructor <;> linarith only [hl,hr,low,high]

end SurveyPropagation.Fourier
