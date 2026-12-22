module
public import SPAnalysis.FieldCosh
import all SPAnalysis.FieldCosh
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

def logCoshCost (x : ℝ) := -Real.log (Real.cosh (x/2))

private theorem logcosh_affine (x : ℝ) : logCoshCost x=Real.log 2-x/2-Real.log (1+Real.exp (-x)) := by
  have eqn : Real.cosh (x/2)=(Real.exp (x/2)*(1+Real.exp (-x)))/2 := by
    rw [Real.cosh_eq,mul_add,mul_one,←Real.exp_add]; congr 2; ring
  rw [logCoshCost,eqn,Real.log_div (mul_pos (Real.exp_pos _) (by positivity)).ne' (by norm_num : (2:ℝ)≠0),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]; ring

/-- Sharp exponential decay after the symmetric shift cancels the affine
part of the singular zero mode. Holds for arbitrary field difference Z. -/
theorem logcosh_copy (u Z : ℝ) : |(logCoshCost (u+Z)+logCoshCost (u-Z))/2-logCoshCost u| ≤
    Real.exp (-|u|)*(1+Real.cosh Z) := by
  let A (x : ℝ) := Real.log (1+Real.exp (-x))
  have pos (x : ℝ) : 0≤A x := Real.log_nonneg (le_add_of_nonneg_right (Real.exp_nonneg _))
  have cap (x : ℝ) : A x≤Real.exp (-x) := by
    have h := Real.log_le_sub_one_of_pos (show 0<1+Real.exp (-x) by positivity)
    simpa [A] using h
  have for_pos (x : ℝ) (hx : 0≤x) :
      |(logCoshCost (x+Z)+logCoshCost (x-Z))/2-logCoshCost x| ≤ Real.exp (-|x|)*(1+Real.cosh Z) := by
    rw [abs_of_nonneg hx,Real.cosh_eq]
    have eqn : (logCoshCost (x+Z)+logCoshCost (x-Z))/2-logCoshCost x=
        A x-(A (x+Z)+A (x-Z))/2 := by simp only [logcosh_affine,A]; ring
    rw [eqn]
    have hi := cap (x+Z); have hj := cap (x-Z)
    rw [neg_add,Real.exp_add] at hi
    rw [neg_sub,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg] at hj
    apply abs_le.mpr
    constructor <;> linarith only [hi,hj,cap x,pos x,pos (x+Z),pos (x-Z),
      Real.exp_nonneg (-x),mul_nonneg (Real.exp_nonneg (-x)) (Real.exp_nonneg Z),
      mul_nonneg (Real.exp_nonneg (-x)) (Real.exp_nonneg (-Z))]
  by_cases hu : 0≤u
  · exact for_pos u hu
  · have even (x : ℝ) : logCoshCost (-x)=logCoshCost x := by simp [logCoshCost,neg_div]
    have h := for_pos (-u) (by linarith)
    rw [show -u+Z= -(u-Z) by ring,show -u-Z= -(u+Z) by ring,even,even,even,abs_neg,add_comm] at h
    exact h

/-- Sum of the two families of translated copies of an exponentially
localized spatial kernel. The central copy is subtracted explicitly. -/
theorem translated_copies {H : ℝ → ℝ} {C P : ℝ} (c0 : 0≤C) (per : 0<P)
    (bound : ∀ z, |H z| ≤ C*Real.exp (-|z|/2)) (x : ℝ) :
    Summable (fun j : ℤ => H (x+P*j)) ∧
    |(∑' j : ℤ, H (x+P*j))-H x| ≤ 2*C*Real.exp (|x|/2)/(Real.exp (P/2)-1) := by
  let a := Real.exp (-P/2)
  let B := C*Real.exp (|x|/2)
  have b0 : 0≤B := mul_nonneg c0 (Real.exp_nonneg _)
  have ap : 0<a := Real.exp_pos _
  have al : a<1 := Real.exp_lt_one_iff.mpr (by linarith only [per])
  have expn (j : ℕ) : Real.exp (-(P*((j:ℝ)+1))/2)=a^(j+1) := by
    rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have trans (d : ℝ) : |H (x+d)| ≤ B*Real.exp (-|d|/2) := by
    have e : |d| ≤ |x+d|+|x| := by simpa only [add_sub_cancel_left] using abs_sub (x+d) x
    have v := Real.exp_le_exp.mpr (show -|x+d|/2 ≤ |x|/2+-|d|/2 by linarith only [e])
    rw [Real.exp_add] at v
    exact (bound _).trans ((mul_le_mul_of_nonneg_left v c0).trans_eq (by dsimp [B]; ring))
  let F (j : ℤ) := H (x+P*j)
  have pos (j : ℕ) : ‖F (j+1)‖ ≤ B*a^(j+1) := by
    dsimp only [F]; rw [Int.cast_add,Int.cast_natCast,Int.cast_one]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg per.le (by positivity : 0≤(j:ℝ)+1)),expn] using trans (P*((j:ℝ)+1))
  have neg (j : ℕ) : ‖F (-(j+1))‖ ≤ B*a^(j+1) := by
    dsimp only [F]; rw [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,mul_neg]
    simpa only [Real.norm_eq_abs,abs_neg,abs_of_nonneg (mul_nonneg per.le (by positivity : 0≤(j:ℝ)+1)),expn] using trans (-(P*((j:ℝ)+1)))
  have sg := (hasSum_geometric_of_lt_one ap.le al).mul_left (B*a)
  have hsc : HasSum (fun j : ℕ => B*a^(j+1)) (B*a*(1-a)⁻¹) := sg.congr_fun fun j => by rw [pow_succ]; ring
  have ps := hsc.summable.of_norm_bounded pos
  have ns := hsc.summable.of_norm_bounded neg
  refine ⟨ps.of_add_one_of_neg_add_one ns,?_⟩
  change |(∑' j : ℤ, F j)-H x|≤_
  rw [tsum_of_add_one_of_neg_add_one ps ns,show F 0=H x by simp [F]]
  rw [show (∑' j : ℕ, F (j+1))+H x+(∑' j : ℕ, F (-(j+1)))-H x =
      (∑' j : ℕ, F (j+1))+(∑' j : ℕ, F (-(j+1))) by ring]
  have bp := norm_tsum_le_tsum_norm (hsc.summable.of_nonneg_of_le (fun _ => norm_nonneg _) pos)
  have bn := norm_tsum_le_tsum_norm (hsc.summable.of_nonneg_of_le (fun _ => norm_nonneg _) neg)
  have dp := ((hsc.summable.of_nonneg_of_le (fun _ => norm_nonneg _) pos).tsum_le_tsum pos hsc.summable).trans_eq hsc.tsum_eq
  have dn := ((hsc.summable.of_nonneg_of_le (fun _ => norm_nonneg _) neg).tsum_le_tsum neg hsc.summable).trans_eq hsc.tsum_eq
  have u := (abs_add_le _ _).trans (add_le_add (bp.trans dp) (bn.trans dn))
  refine u.trans_eq ?_
  have ep := Real.one_lt_exp_iff.mpr (half_pos per)
  have inv : a=(Real.exp (P/2))⁻¹ := by unfold a; rw [←Real.exp_neg]; congr 1; ring
  rw [inv]; unfold B; field_simp; ring

end SurveyPropagation.Fourier
