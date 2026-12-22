module
public import SPAnalysis.OneInsertion
import all SPAnalysis.OneInsertion
public import SPAnalysis.RootRadial
import all SPAnalysis.RootRadial
@[expose] public section


noncomputable section
open MeasureTheory Set

namespace SurveyPropagation.Fourier

def insertedScale (s : ℝ) (p : Message) := (1-(p:ℝ))/(1-s*(p:ℝ))

private theorem inserted_ratio (a b : Factor) (p : Message) :
    siteRatio (SurveyPropagation.insert a p) b=siteRatio a b*insertedScale (fieldShare a b) p := by
  have d := add_pos a.2.1 b.2.1
  have eqn : (a:ℝ)*(1-(p:ℝ))+(b:ℝ) = ((a:ℝ)+(b:ℝ))*(1-fieldShare a b*(p:ℝ)) := by
    unfold fieldShare
    field_simp [d.ne']
    ring
  simp only [siteRatio,SurveyPropagation.insert,insertedScale]
  rw [eqn,div_mul_div_comm]
  ring

private theorem flipped_ratio (a b : Factor) (p : Message) :
    siteRatio a (SurveyPropagation.insert b p)=siteRatio a b*insertedScale (fieldShare b a) p := by
  have sym (x y : Factor) : siteRatio x y=siteRatio y x := by
    simp only [siteRatio,add_comm,mul_comm]
  rw [sym,inserted_ratio,sym b a]

/-- For a fixed positive mode, its cosine transform with an insertion of
size p is an explicit rational function of p and the two field shares.
Here the two fields are arbitrary deterministic inputs. -/
theorem positive_mode_generating (a b : Factor) (p : Message) (j : ℕ) :
    (∫ t : ℝ, density (j+1) t * feature (j+1) t p * Real.cos (t*fieldDifference (a,b))) =
      2*radialScale (fieldShare a b)^(j+1)/((j:ℝ)+1) *
      (insertedScale (fieldShare a b) p^(j+1)+insertedScale (fieldShare b a) p^(j+1)-2) := by
  have h := single_mode p (j+1) (a,b)
  have integrand (t : ℝ) : singleGround p (j+1) t * character (j+1) t (a,b) =
      fieldAmplitude a b^(j+1)*(density (j+1) t*feature (j+1) t p*Real.cos (t*fieldDifference (a,b))) := by
    rw [character,pair_mode_real]
    unfold singleGround; ring
  simp_rw [integrand,integral_const_mul] at h
  change _ = 2*(siteRatio (SurveyPropagation.insert a p) b^(j+1)/((j:ℝ)+1)+
    siteRatio a (SurveyPropagation.insert b p)^(j+1)/((j:ℝ)+1)-
    2*(siteRatio a b^(j+1)/((j:ℝ)+1))) at h
  rw [inserted_ratio,flipped_ratio,←fieldAmplitude_mul_scale] at h
  apply mul_left_cancel₀ (pow_ne_zero (j+1)
    (show fieldAmplitude a b ≠ 0 from (Real.sqrt_pos.mpr (mul_pos a.2.1 b.2.1)).ne'))
  rw [h]
  simp only [mul_pow]; ring

/-- The singular mode has a finite cosine transform after subtracting its
constant part. Its two insertions shift the physical field difference by
opposite amounts. -/
theorem zero_mode_generating (a b : Factor) (p : Message) :
    let z := fieldDifference (a,b)
    let L (t : ℝ) := -Real.log (Real.cosh (t/2))
    (∫ t : ℝ, density 0 t*(Real.cos (t*logCost p)-1)*Real.cos (t*z)) =
      2*(L (z-logCost p)+L (z+logCost p)-2*L z) := by
  have feat (t : ℝ) : feature 0 t p=Real.cos (t*logCost p)-1 := by
    simp [feature,mark,node,logCost,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have ch (t : ℝ) : character 0 t (a,b)=Real.cos (t*fieldDifference (a,b)) := by
    simpa only [character,pow_zero,one_mul] using pair_mode_real 0 t (a,b)
  have left : fieldDifference (SurveyPropagation.insert a p,b)=fieldDifference (a,b)-logCost p := by
    simp only [fieldDifference,SurveyPropagation.insert,logCost,Real.log_mul a.2.1.ne' (sub_pos.mpr p.2.2).ne']; ring
  have right : fieldDifference (a,SurveyPropagation.insert b p)=fieldDifference (a,b)+logCost p := by
    simp only [fieldDifference,SurveyPropagation.insert,logCost,Real.log_mul b.2.1.ne' (sub_pos.mpr p.2.2).ne']; ring
  have h := single_mode p 0 (a,b)
  simp_rw [singleGround,feat,ch] at h
  change _ = 2*(-Real.log (Real.cosh (fieldDifference (SurveyPropagation.insert a p,b)/2))+
    -Real.log (Real.cosh (fieldDifference (a,SurveyPropagation.insert b p)/2))-
    2*(-Real.log (Real.cosh (fieldDifference (a,b)/2)))) at h
  rwa [left,right] at h

end SurveyPropagation.Fourier
