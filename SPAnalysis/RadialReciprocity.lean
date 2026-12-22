module
public import SPAnalysis.RationalSeries
import all SPAnalysis.RationalSeries
public import SPAnalysis.WarningUniqueness
import all SPAnalysis.WarningUniqueness
@[expose] public section


noncomputable section
open Complex
open scoped BigOperators
namespace SurveyPropagation.Fourier

private theorem real_series {C : ℕ → ℂ} {p : ℝ} {F : ℂ}
    (h : HasSum (fun j => C j*(p:ℂ)^(j+1)) F) :
    HasSum (fun j => (C j).re*p^(j+1)) F.re := by
  simpa only [Complex.reCLM_apply,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using Complex.reCLM.hasSum h

theorem radial_explicit (s : ℝ) (r n : ℕ) :
    (radialCoeff s r (n+1)).re=(rationalCoeff s (s-1) 1 r n).re := by
  let F (p : Message) := (radialMap s r (p:ℂ)).re - s^r
  apply warning_series_unique (F:=F) (A:=fun i => (radialCoeff s r (i+1)).re)
    (B:=fun i => (rationalCoeff s (s-1) 1 r i).re) _ _ n
  · intro p
    have hp : ‖(p:ℂ)‖<1 := by simpa only [Complex.norm_real,Real.norm_of_nonneg p.2.1] using p.2.2
    have tail := (hasSum_nat_add_iff' 1).mpr (radial_taylor s r hp)
    have c : radialCoeff s r 0=(s:ℂ)^r := by simp [radialCoeff,radialMap]
    simpa only [Finset.sum_range_one,c,pow_zero,mul_one,Complex.sub_re,←Complex.ofReal_pow,
      Complex.ofReal_one,Complex.ofReal_re,F] using real_series tail
  · intro p
    have hp : ‖(1:ℂ)*(p:ℂ)‖<1 := by simpa only [one_mul,Complex.norm_real,Real.norm_of_nonneg p.2.1] using p.2.2
    have den : (1:ℂ)-(p:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast p.2.2.ne')
    have expan := real_series (rational_series (s:ℂ) ((s:ℂ)-1) 1 (p:ℂ) r hp)
    have eqn : (s:ℂ)+((s:ℂ)-1)*(p:ℂ)/(1-1*(p:ℂ))=((s:ℂ)-(p:ℂ))/(1-(p:ℂ)) := by
      rw [one_mul]; field_simp [den]; ring
    simpa only [eqn,Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re,F,radialMap] using expan

theorem inserted_scale_series {s : ℝ} (s0 : 0≤ s) (s1 : s≤1) (p : Message) (n : ℕ) :
    HasSum (fun r => (rationalCoeff 1 ((s:ℂ)-1) s n r).re*(p:ℝ)^(r+1)) (insertedScale s p^n-1) := by
  have small := (mul_le_of_le_one_left p.2.1 s1).trans_lt p.2.2
  have hp : ‖(s:ℂ)*(p:ℂ)‖<1 := by
    rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg s0 p.2.1)]; exact small
  have den : (1:ℂ)-(s:ℂ)*(p:ℂ)≠0 := by exact_mod_cast (sub_pos.mpr small).ne'
  have eqn : (1:ℂ)+((s:ℂ)-1)*(p:ℂ)/(1-(s:ℂ)*(p:ℂ)) = (insertedScale s p : ℂ) := by
    unfold insertedScale; push_cast; field_simp [den]; ring
  have h := real_series (rational_series 1 ((s:ℂ)-1) s (p:ℂ) n hp)
  simpa only [eqn,one_pow,Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re] using h

theorem insertion_radial_exchange (s : ℝ) (r n : ℕ) :
    ((n:ℝ)+1)*(radialCoeff s (r+1) (n+1)).re =
      ((r:ℝ)+1)*(rationalCoeff 1 ((s:ℂ)-1) s (n+1) r).re := by
  rw [radial_explicit]
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Nat.cast_add_one,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero]
    using congrArg Complex.re (rational_exchange (s:ℂ) r n)

end SurveyPropagation.Fourier
