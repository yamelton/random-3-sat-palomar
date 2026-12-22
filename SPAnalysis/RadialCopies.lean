module
public import SPAnalysis.ExpectedRadial
import all SPAnalysis.ExpectedRadial
public import SPAnalysis.SpatialCopies
import all SPAnalysis.SpatialCopies
@[expose] public section


noncomputable section
open Complex MeasureTheory Set
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

def logisticShare (z : ℝ) := (1+Real.exp (-z))⁻¹

private theorem share_range (z : ℝ) : 0 < logisticShare z ∧ logisticShare z < 1 := by
  have ep := Real.exp_pos (-z)
  constructor
  · unfold logisticShare; positivity
  · unfold logisticShare; rw [inv_lt_one₀ (by positivity)]; linarith

private theorem share_neg (z : ℝ) : logisticShare (-z) = 1-logisticShare z := by
  simp only [logisticShare,neg_neg,Real.exp_neg]
  field_simp
  ring

private theorem share_error (z : ℝ) : 1-logisticShare z ≤ Real.exp (-z) := by
  let e := Real.exp (-z)
  have ep : 0 < e := Real.exp_pos _
  have d : 0 < 1+e := by positivity
  change 1-(1+e)⁻¹ ≤ e
  rw [← one_div]
  apply (mul_le_mul_iff_of_pos_right d).mp
  field_simp
  nlinarith [sq_nonneg e]

private theorem complement_scale (s : ℝ) : radialScale (1-s)=radialScale s := by
  unfold radialScale; congr 1; ring

private theorem spatial_scale (z : ℝ) : radialScale (logisticShare z) ≤ Real.exp (-|z|/2) := by
  have onpos (x : ℝ) (hx : 0≤x) : radialScale (logisticShare x) ≤ Real.exp (-|x|/2) := by
    obtain ⟨p,u⟩ := share_range x
    rw [abs_of_nonneg hx,radialScale,Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -x/2 + -x/2 = -x by ring]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr u.le) u.le).trans (share_error x)
  by_cases h : 0≤z
  · exact onpos z h
  · simpa only [share_neg,complement_scale,abs_neg] using onpos (-z) (by linarith)

private def term (s V : ℝ) (r n : ℕ) : ℝ :=
  (radialCoeff s r n * ((V*radialScale s : ℝ):ℂ)^n).re

private theorem positive_terms {s V : ℝ} (hs : 0<s) (hu : s<1) (v0 : 0≤V) (v1 : V≤1)
    (r N : ℕ) : (∑ j ∈ Finset.range N, |term s V r (j+1)|) ≤ 7*radialScale s := by
  let b := radialScale s
  let t := ((1+s)/2)⁻¹*(V*b)
  let q := Real.sqrt (1/2)
  have b0 : 0≤b := Real.sqrt_nonneg _
  have den : 0 < (1+s)/2 := by positivity
  have t0 : 0≤t := mul_nonneg (inv_nonneg.mpr den.le) (mul_nonneg v0 b0)
  have vsmall := mul_le_of_le_one_left b0 v1
  have tq : t≤q := by
    refine (mul_le_mul_of_nonneg_left vsmall (inv_nonneg.mpr den.le)).trans ?_
    simpa only [div_eq_inv_mul,b,q] using radial_ratio hs hu
  have tb : t≤2*b := by
    have d : ((1+s)/2)⁻¹ ≤ 2 := by rw [inv_le_comm₀ den (by norm_num : (0:ℝ)<2)]; norm_num; linarith
    exact mul_le_mul d vsmall (mul_nonneg v0 b0) (by norm_num)
  have q0 : 0≤q := Real.sqrt_nonneg _
  have q7 : q≤5/7 := by apply Real.sqrt_le_iff.mpr; norm_num
  have ql : q<1 := by linarith
  have hj (j : ℕ) : |term s V r (j+1)|≤2*b*q^j := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg v0 b0)]
    have h := mul_le_mul_of_nonneg_right (radial_coeff_bound hs hu r (j+1)) (pow_nonneg (mul_nonneg v0 b0) (j+1))
    refine h.trans ?_
    rw [←mul_pow, pow_succ, mul_comm (_^j)]
    exact mul_le_mul tb (pow_le_pow_left₀ t0 tq _) (pow_nonneg t0 _) (mul_nonneg (by norm_num) b0)
  refine (Finset.sum_le_sum (fun i _ => hj i)).trans ?_
  rw [← Finset.mul_sum]
  have geo := hasSum_geometric_of_lt_one q0 ql
  have bound := (geo.summable.sum_le_tsum (Finset.range N) (fun i _ => pow_nonneg q0 i)).trans_eq geo.tsum_eq
  have cap : (1-q)⁻¹ ≤ 7/2 := by
    rw [←one_div,div_le_iff₀ (sub_pos.mpr ql)]; linarith
  exact (mul_le_mul_of_nonneg_left (bound.trans cap) (mul_nonneg (by norm_num) b0)).trans_eq (by ring)

private theorem term_zero (s V : ℝ) (r : ℕ) : term s V r 0=s^r := by
  simp [term,radialCoeff,radialMap,←Complex.ofReal_pow]

private theorem constant_cost {s : ℝ} (p : 0≤s) (u : s≤1) (r : ℕ) (hr : 0<r) :
    |(s^r+(1-s)^r-1)/2| ≤ r*(1-s)/2 := by
  have t := sub_nonneg.mpr u
  have sub1 : 1-s ≤ 1 := by linarith
  have power {x : ℝ} (x0 : 0≤x) (x1 : x≤1) : x^r ≤ x := by
    obtain ⟨n,eqn⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [eqn,pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ x0 x1 : x^n≤1) x0
  have b := one_add_mul_le_pow (show -2 ≤ s-1 by linarith) r
  rw [show 1+(s-1)=s by ring] at b
  rw [abs_of_nonpos (by linarith only [power p u,power t sub1] : (s^r+(1-s)^r-1)/2 ≤ 0)]
  linarith only [b, pow_nonneg t r]

/-- The average of the two orientations, with the constant one half removed. -/
def truncatedSpatialMoment (z V : ℝ) (r N : ℕ) : ℝ :=
  let s := logisticShare z
  ((∑ i ∈ Finset.range (N+1), term s V r i) +
    (∑ i ∈ Finset.range (N+1), term (1-s) V r i) - 1)/2

theorem logistic_field_share (a b : Factor) : logisticShare (fieldDifference (a,b))=fieldShare a b := by
    simp only [logisticShare,fieldDifference,neg_sub,Real.exp_sub,Real.exp_log a.2.1,
      Real.exp_log b.2.1,fieldShare]
    field_simp [a.2.1.ne',(add_pos a.2.1 b.2.1).ne']

theorem spatial_expansion (z V : ℝ) (r N : ℕ) :
    let s := logisticShare z
    truncatedSpatialMoment z V r N = (s^r+(1-s)^r-1)/2+
      ∑ j ∈ Finset.range N, (V*radialScale s)^(j+1)*
        ((radialCoeff s r (j+1)).re+(radialCoeff (1-s) r (j+1)).re)/2 := by
  dsimp only
  let s := logisticShare z
  have e (u : ℝ) (i : ℕ) : term u V r i=(radialCoeff u r i).re*(V*radialScale u)^i := by
    simp only [term,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [truncatedSpatialMoment]
  simp only [Finset.sum_range_succ',term_zero]
  simp only [e,complement_scale]
  rw [←Finset.sum_div]
  simp_rw [mul_add,Finset.sum_add_distrib]
  simp only [mul_comm ((V*radialScale (logisticShare z))^_)]
  ring

theorem physical_spatial_moment (a b : Factor) (r N : ℕ) :
    truncatedSpatialMoment (fieldDifference (a,b)) (fieldAmplitude a b) r N =
      ((radialPartial a b r N).re + (radialPartial b a r N).re - 1)/2 := by
  have orient (a b : Factor) : (∑ i ∈ Finset.range (N+1),
      term (fieldShare a b) (fieldAmplitude a b) r i) = (radialPartial a b r N).re := by
    simp only [term,fieldAmplitude_mul_scale,radialPartial,Complex.re_sum]
  rw [truncatedSpatialMoment,logistic_field_share,fieldShare_complement,orient]
  rw [show fieldAmplitude a b=fieldAmplitude b a by simp only [fieldAmplitude,mul_comm],orient]

theorem measurable_spatial_moment (r N : ℕ) :
    Measurable fun p : ℝ × ℝ => truncatedSpatialMoment p.1 p.2 r N := by
  have mt {s : ℝ × ℝ → ℝ} (ms : Measurable s) (i : ℕ) :
      Measurable fun p : ℝ × ℝ => term (s p) p.2 r i := by
    unfold term
    apply Complex.measurable_re.comp
    apply Measurable.mul ((radialCoeff_continuous r i).measurable.comp ms)
    apply Measurable.pow_const
    apply Complex.measurable_ofReal.comp
    exact measurable_snd.mul ((ms.mul (measurable_const.sub ms)).sqrt)
  have hs : Measurable fun p : ℝ × ℝ => logisticShare p.1 := by unfold logisticShare; fun_prop
  unfold truncatedSpatialMoment
  exact (((Finset.measurable_sum (Finset.range (N+1)) (fun i _ => mt hs i)).add
    (Finset.measurable_sum (Finset.range (N+1)) (fun i _ => mt (measurable_const.sub hs) i))).sub
    measurable_const).div_const 2

private theorem spatial_even (z V : ℝ) (r N : ℕ) :
    truncatedSpatialMoment (-z) V r N = truncatedSpatialMoment z V r N := by
  simp only [truncatedSpatialMoment,share_neg,sub_sub_cancel]; ring

/-- Uniform envelope for applying Poisson summation to the finite moment
expansion. The constant is the one used by the numerical program. -/
theorem spatial_moment_bound {V : ℝ} (v0 : 0≤V) (v1 : V≤1)
    (r N : ℕ) (hr : 0<r) (z : ℝ) :
    |truncatedSpatialMoment z V r N| ≤ (r/2+7)*Real.exp (-|z|/2) := by
  have hzpos (x : ℝ) (hx : 0≤x) :
      |truncatedSpatialMoment x V r N| ≤ (r/2+7)*Real.exp (-|x|/2) := by
    let s := logisticShare x
    obtain ⟨hp,hu⟩ := share_range x
    have sp : 0<1-s := sub_pos.mpr hu
    have su : 1-s<1 := sub_lt_self _ hp
    let S (u : ℝ) := ∑ j ∈ Finset.range N, term u V r (j+1)
    have sumcap {u : ℝ} (p : 0<u) (q : u<1) : |S u| ≤ 7*radialScale u :=
      (Finset.abs_sum_le_sum_abs _ _).trans (positive_terms p q v0 v1 r N)
    have eqn : truncatedSpatialMoment x V r N =
      (s^r+(1-s)^r-1)/2 + (S s+S (1-s))/2 := by
      simp only [truncatedSpatialMoment,Finset.sum_range_succ',term_zero,S,s]; ring
    have added := (abs_add_le (S s) (S (1-s))).trans (add_le_add (sumcap hp hu) (sumcap sp su))
    rw [complement_scale] at added
    have ec : Real.exp (-x) ≤ Real.exp (-|x|/2) := Real.exp_le_exp.mpr (by rw [abs_of_nonneg hx]; linarith)
    have base := (constant_cost hp.le hu.le r hr).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((share_error x).trans ec) (Nat.cast_nonneg r)) (by norm_num))
    rw [eqn]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_div, abs_of_pos (two_pos : (0:ℝ)<2)] at base ⊢
    change |s^r+(1-s)^r-1|/2 ≤ r*Real.exp (-|x|/2)/2 at base
    have cap : radialScale s ≤ Real.exp (-|x|/2) := spatial_scale x
    linarith only [base,added,cap]
  by_cases h : 0≤z
  · exact hzpos z h
  · simpa only [spatial_even,abs_neg] using hzpos (-z) (by linarith)

/-- The noncentral spatial copies in the finite moment expansion, before
averaging over the fields, at every positive sampling period. -/
theorem spatial_moment_copies {V P : ℝ} (v0 : 0≤V) (v1 : V≤1) (period : 0<P)
    (r N : ℕ) (hr : 0<r) (z : ℝ) :
    Summable (fun j : ℤ => truncatedSpatialMoment (z+P*j) V r N) ∧
    |(∑' j : ℤ, truncatedSpatialMoment (z+P*j) V r N)-truncatedSpatialMoment z V r N| ≤
      2*((r:ℝ)/2+7)*Real.exp (|z|/2)/(Real.exp (P/2)-1) := by
  exact translated_copies (H:=fun x => truncatedSpatialMoment x V r N) (by positivity)
    period (spatial_moment_bound v0 v1 r N hr) z

end SurveyPropagation.Fourier
