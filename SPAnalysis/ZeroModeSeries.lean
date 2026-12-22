module
public import SPAnalysis.ModeGenerating
import all SPAnalysis.ModeGenerating
public import SPAnalysis.ModeSeries
import all SPAnalysis.ModeSeries
public import SPAnalysis.WarningUniqueness
import all SPAnalysis.WarningUniqueness
@[expose] public section


noncomputable section
open MeasureTheory
namespace SurveyPropagation.Fourier

def shareLog (s : ℝ) (p : Message) := -Real.log (1-s*(p:ℝ))

private theorem share_range (a b : Factor) : 0≤fieldShare a b ∧ fieldShare a b≤1 :=
  ⟨div_nonneg a.2.1.le (add_pos a.2.1 b.2.1).le,
    (div_le_one (add_pos a.2.1 b.2.1)).mpr (le_add_of_nonneg_right b.2.1.le)⟩

private theorem inserted_sum_log (a b : Factor) (p : Message) :
    Real.log ((a:ℝ)*(1-(p:ℝ))+(b:ℝ))=Real.log ((a:ℝ)+(b:ℝ))-shareLog (fieldShare a b) p := by
  have ds := add_pos a.2.1 b.2.1
  have eqn : (a:ℝ)*(1-(p:ℝ))+(b:ℝ) = ((a:ℝ)+(b:ℝ))*(1-fieldShare a b*(p:ℝ)) := by
    unfold fieldShare; field_simp [ds.ne']; ring
  have small := (mul_le_of_le_one_left p.2.1 (share_range a b).2).trans_lt p.2.2
  rw [eqn,Real.log_mul ds.ne' (sub_pos.mpr small).ne',shareLog,sub_neg_eq_add]

theorem zero_mode_log (a b : Factor) (p : Message) :
    (∫ t : ℝ, Real.cos (t*fieldDifference (a,b))*(density 0 t*feature 0 t p)) =
      2*(Real.log (1-(p:ℝ))+shareLog (fieldShare a b) p+shareLog (fieldShare b a) p) := by
  have ch (t : ℝ) : character 0 t (a,b)=Real.cos (t*fieldDifference (a,b)) := by
    simpa only [character,pow_zero,one_mul] using pair_mode_real 0 t (a,b)
  have h := single_mode p 0 (a,b)
  simp_rw [ch,singleGround,mul_comm (density 0 _ * feature 0 _ p)] at h
  rw [h]; congr 1
  change siteMode 0 (SurveyPropagation.insert a p,b)+siteMode 0 (a,SurveyPropagation.insert b p)-
    2*siteMode 0 (a,b)=_
  simp only [zero_site_log_fields,SurveyPropagation.insert,Real.log_mul a.2.1.ne' (sub_pos.mpr p.2.2).ne',
    Real.log_mul b.2.1.ne' (sub_pos.mpr p.2.2).ne']
  rw [inserted_sum_log,add_comm (a:ℝ) ((b:ℝ)*(1-(p:ℝ))),inserted_sum_log,add_comm (b:ℝ) (a:ℝ)]
  ring

theorem share_log_series {s : ℝ} (s0 : 0≤ s) (s1 : s≤1) (p : Message) :
    HasSum (fun j : ℕ => (s^(j+1)/((j:ℝ)+1))*(p:ℝ)^(j+1)) (shareLog s p) := by
  have small := (mul_le_of_le_one_left p.2.1 s1).trans_lt p.2.2
  apply (Real.hasSum_pow_div_log_of_abs_lt_one
    ((abs_of_nonneg (mul_nonneg s0 p.2.1)).trans_lt small)).congr_fun
  intro j; rw [mul_pow]; ring

private def unitField : Factor := ⟨1, by norm_num, by norm_num⟩

def zeroIntegral (r : ℕ) (z : ℝ) := ∫ t : ℝ, Real.cos (t*z)*
  (density 0 t*(coefficient (node 0 t) (r+1)).re)

private theorem zero_bound_int {f : ℝ → ℝ} (fi : Integrable f) (z : ℝ) :
    Integrable (fun t : ℝ => Real.cos (t*z)*f t) := by
  apply fi.norm.mono' ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable.mul fi.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖Real.cos (t*z)*f t‖ ≤ ‖f t‖
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

theorem zero_cosine_difference (a b : Factor) (r : ℕ) :
    zeroIntegral r (fieldDifference (a,b))-zeroIntegral r 0 =
      2*((fieldShare a b)^(r+1)/((r:ℝ)+1)+(fieldShare b a)^(r+1)/((r:ℝ)+1)-
        2*(1/2:ℝ)^(r+1)/((r:ℝ)+1)) := by
  let z := fieldDifference (a,b)
  let H (t : ℝ) := Real.cos (t*z)-1
  have hm : Measurable H := by dsimp [H]; fun_prop
  have hi : Integrable (fun t => density 0 t*(H t)^2) := by
    apply ((zero_density_integrable z).const_mul (-2)).mono' ((density_meas 0).mul (hm.pow_const 2)).aestronglyMeasurable
    filter_upwards [] with t
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_nonneg ..) (sq_nonneg _))]
    dsimp [H]; have h := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (t*z))) (by linarith only [Real.neg_one_le_cos (t*z)] : 0≤1+Real.cos (t*z))
    have q := mul_nonneg (density_nonneg 0 t) h
    nlinarith only [q]
  let F (p : Message) := 2*(shareLog (fieldShare a b) p + shareLog (fieldShare b a) p-
    2*shareLog (1/2) p)
  let I (j : ℕ) := zeroIntegral j z-zeroIntegral j 0
  let C (j : ℕ) := 2*((fieldShare a b)^(j+1)/((j:ℝ)+1)+(fieldShare b a)^(j+1)/((j:ℝ)+1)-
    2*(1/2:ℝ)^(j+1)/((j:ℝ)+1))
  change I r=C r
  apply warning_series_unique (A:=I) (B:=C) (F:=F) _ _ r
  · intro p
    have split {f : ℝ → ℝ} (fi : Integrable f) :
        (∫ t : ℝ, H t*f t)=(∫ t, Real.cos (t*z)*f t)-(∫ t, Real.cos (t*0)*f t) := by
      simp only [H,sub_mul,one_mul,mul_zero,Real.cos_zero,integral_sub (zero_bound_int fi z) fi]
    have hs := warning_mode_series 0 H hm hi p
    have ch (j : ℕ) : (∫ t : ℝ, H t*(density 0 t*(coefficient (node 0 t) (j+1)).re))= I j :=
      split (zero_coefficient_integrable j)
    have feat (t : ℝ) : feature 0 t p=Real.cos (t*logCost p)-1 := by
      simp [feature,mark,node,logCost,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    have fi : Integrable (fun t : ℝ => density 0 t*feature 0 t p) := by
      simpa only [feat] using zero_density_integrable (logCost p)
    have base := zero_mode_log unitField unitField p
    have zz : fieldDifference (unitField,unitField)=0 := sub_self _
    have mid : fieldShare unitField unitField=1/2 := by norm_num [unitField,fieldShare]
    rw [zz,mid] at base
    simp_rw [ch] at hs
    rw [split fi,zero_mode_log a b p,base] at hs
    convert! hs using 1; dsimp [F]; ring
  · intro p
    have aa := share_log_series (share_range a b).1 (share_range a b).2 p
    have bb := share_log_series (share_range b a).1 (share_range b a).2 p
    have hh := share_log_series (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) p
    convert! (((aa.add bb).sub (hh.mul_left 2)).mul_left 2) using 1
    funext j; dsimp [C]; ring

end SurveyPropagation.Fourier
