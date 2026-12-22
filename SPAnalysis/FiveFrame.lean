module
public import SPAnalysis.FiveGramTests
import all SPAnalysis.FiveGramTests
public import SPAnalysis.CheckedSections
import all SPAnalysis.CheckedSections
public import SPAnalysis.RateSections
import all SPAnalysis.RateSections
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global
set_option maxRecDepth 8000

def fiveLo : ℝ := 2018/100
def fiveHi : ℝ := 2219/100
def lowRate : ℝ≥0 := ⟨5*fiveLo/2,by norm_num [fiveLo]⟩
def highRate : ℝ≥0 := ⟨5*fiveHi/2,by norm_num [fiveHi]⟩
def fiveTarget : ℝ := (99/100)/rateLoss lowRate highRate
def fiveUpper (i : ℕ) := inputUpper boundsFive (11/4) i
def fiveWeight (i : ℕ) := 4*(fiveUpper i)^3

private theorem coe_low : (lowRate : ℝ) = 5 * fiveLo / 2 := rfl
private theorem coe_high : (highRate : ℝ) = 5 * fiveHi / 2 := rfl

private theorem stored_target (valid : ok fiveSigma=true) : fiveSigma.Contains fiveTarget := by
  have lo : boundsFive.left.Contains fiveLo := by
    simpa only [fiveLo] using! I.contains_rat 2018 100 (by decide)
  have hi : boundsFive.right.Contains fiveHi := by
    simpa only [fiveHi] using! I.contains_rat 2219 100 (by decide)
  have q : (qBound 5).Contains (99/100) := by
    simpa only [Int.cast_ofNat] using! I.contains_rat 99 100 (by decide)
  have den : 0<(powI (add boundsFive.left boundsFive.right) 2).lo := by
    by_contra h
    let d := powI (add boundsFive.left boundsFive.right) 2
    have bad : recipPos d=invalid := by simp [recipPos,d,h]
    have zero (a : I) : mul a invalid=invalid := by simp [mul,show ok invalid=false by decide]
    change ok (mul (qBound 5) (mul _ (recipPos d)))=true at valid
    rw [bad,zero,zero] at valid; contradiction
  have val := I.contains_mul q (I.contains_divPos (I.contains_scale (I.contains_mul lo hi) 4)
    (I.contains_powI (I.contains_add lo hi) 2) den)
  convert! val using 1 <;> norm_num [fiveTarget,rateLoss,coe_low,coe_high,fiveLo,fiveHi]

theorem five_upper_caps {x : SurveyPropagation.Law} (hx : Common.inClass 5 x) (i : ℕ) :
    SurveyPropagation.moment x (i+1)≤fiveUpper i := by
  obtain ⟨inp⟩ := five_moment_input x hx
  exact capped_input_upper inp hx.2.2.2 i

theorem five_upper_pos (i : ℕ) : 0<fiveUpper i := by
  have h := five_upper_caps (Common.initial_mem 5) i
  rw [initial_moment] at h; exact (pow_pos (by norm_num : (0:ℝ)<1/2) _).trans_le h

theorem five_rate_frame (data : FiveTests) {t : ℝ} (ht : t∈domain 5) (x y : SurveyPropagation.Law)
    (hx : Common.inClass 5 x) (hy : Common.inClass 5 y) (s : Icc (0:ℝ) 1) :
    RateFrame (countRate 5 t.toNNReal) (mixedWarnings (productLaw 4 (by decide) x) (productLaw 4 (by decide) y) s)
      fiveWeight (99/100) := by
  let w := mixedWarnings (productLaw 4 (by decide) x) (productLaw 4 (by decide) y) s
  obtain ⟨ix⟩ := five_moment_input x hx
  obtain ⟨iy⟩ := five_moment_input y hy
  have target : (1/50:ℝ)<fiveTarget := by norm_num [fiveTarget,rateLoss,coe_low,coe_high,fiveLo,fiveHi]
  have τbox : fiveTau.Contains (1/50:ℝ) := by simpa only [Int.cast_one,Int.cast_ofNat] using! I.contains_rat 1 50 (by decide)
  have cap : boundsFive.cap.Contains (11/4:ℝ) := by simpa only [Int.cast_ofNat] using! I.contains_rat 11 4 (by decide)
  have endpoint (r : ℝ≥0) {box : I} (rate : box.Contains (2*(r:ℝ)/5)) {out : GramResult}
      (tr : GramTrace 5 boundsFive data.tables fiveSigma fiveTau box box out) : RateFrame r w fiveWeight fiveTarget := by
    have a : (momentScale 5 box).Contains (4*(r:ℝ)) := by
      have p := I.contains_overNat (I.contains_scale rate (5*(5-1))) (by decide : 0<2)
      convert! p using 1 <;> norm_num <;> ring
    have rr : (scale box 5).Contains (2*(r:ℝ)) := by convert I.contains_scale rate 5 using 1 <;> norm_num <;> ring
    intro ids g
    have q := checked_sections tr data.built (five_test_dimension tr).le (by decide) x y ix iy s r (by norm_num : (0:ℝ)≤1/50)
      target (stored_target (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tr.parameters.2.1).1).2) τbox rr a (by positivity) cap (by norm_num) ids g
    convert! q using 1
    apply Finset.sum_congr rfl; intro i _
    simp only [fiveWeight,fiveUpper]; ring
  have lo : RateFrame lowRate w fiveWeight fiveTarget := endpoint lowRate (by
    have h := I.contains_rat 2018 100 (by decide)
    convert! h using 1 <;> norm_num [coe_low,fiveLo]) data.left
  have hi : RateFrame highRate w fiveWeight fiveTarget := endpoint highRate (by
    have h := I.contains_rat 2219 100 (by decide)
    convert! h using 1 <;> norm_num [coe_high,fiveHi]) data.right
  have lb : fiveLo≤t := by
    have h := ht.1; norm_num [domain,leftDensity,fiveLo] at h ⊢; linarith only [h,Real.log_two_gt_d9]
  have ub : t≤fiveHi := by
    have h := ht.2; norm_num [domain,rightDensity,fiveHi] at h ⊢; linarith only [h,Real.log_two_lt_d9]
  let u : ℝ≥0 := ⟨(fiveHi-t)/(fiveHi-fiveLo),div_nonneg (sub_nonneg.mpr ub) (by norm_num [fiveHi,fiveLo])⟩
  let v : ℝ≥0 := ⟨(t-fiveLo)/(fiveHi-fiveLo),div_nonneg (sub_nonneg.mpr lb) (by norm_num [fiveHi,fiveLo])⟩
  have uv : u+v=1 := by apply NNReal.eq; change (fiveHi-t)/(fiveHi-fiveLo)+(t-fiveLo)/(fiveHi-fiveLo)=1; norm_num [fiveHi,fiveLo]; ring
  have eqn : u*lowRate+v*highRate=countRate 5 t.toNNReal := by
    apply NNReal.eq
    simp only [coe_low,coe_high,countRate,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,Real.coe_toNNReal t (density_pos 5 (by decide) t ht).le]
    change (fiveHi-t)/(fiveHi-fiveLo)*(5*fiveLo/2)+(t-fiveLo)/(fiveHi-fiveLo)*(5*fiveHi/2) = _
    norm_num [fiveHi,fiveLo]; ring
  have fr := rate_frame_between w (a:=lowRate) (b:=highRate) (by change (0:ℝ)<5*fiveLo/2; norm_num [fiveLo])
    (by change (0:ℝ)<5*fiveHi/2; norm_num [fiveHi]) uv
    fiveWeight (fun i => mul_nonneg (by norm_num) (pow_nonneg (five_upper_pos i).le _))
    (by linarith only [target] : 0≤fiveTarget) lo hi
  rw [eqn,show rateLoss lowRate highRate*fiveTarget=(99/100:ℝ) by norm_num [rateLoss,fiveTarget,coe_low,coe_high,fiveHi,fiveLo]] at fr
  exact fr

end SPA.Global
