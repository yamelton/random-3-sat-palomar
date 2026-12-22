module
public import SPAnalysis.FrequencyGrowth
import all SPAnalysis.FrequencyGrowth
public import SPAnalysis.FieldModes
import all SPAnalysis.FieldModes
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

def radialMap (s : ℝ) (r : ℕ) (z : ℂ) := (((s:ℂ)-z)/(1-z))^r

def radialCoeff (s : ℝ) (r n : ℕ) : ℂ := iteratedDeriv n (radialMap s r) 0/(n.factorial:ℂ)

def radialScale (s : ℝ) := Real.sqrt (s*(1-s))

private theorem radial_diff (s : ℝ) (r : ℕ) : DifferentiableOn ℂ (radialMap s r) (ball 0 1) := by
  intro z hz
  have ne : (1:ℂ)-z ≠ 0 := by
    intro he; have := mem_ball_zero_iff.mp hz
    rw [←sub_eq_zero.mp he,norm_one] at this; exact lt_irrefl _ this
  exact (((differentiableAt_const _).sub differentiableAt_id).div
    ((differentiableAt_const _).sub differentiableAt_id) ne).pow r |>.differentiableWithinAt

theorem radial_taylor (s : ℝ) (r : ℕ) {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n => radialCoeff s r n*z^n) (radialMap s r z) := by
  apply (Complex.hasSum_taylorSeries_on_ball (radial_diff s r) (mem_ball_zero_iff.mpr hz)).congr_fun
  intro n; simp only [sub_zero,smul_eq_mul,radialCoeff,div_eq_mul_inv]; ring

private theorem radial_disk {s : ℝ} (hu : s<1) {z : ℂ} (hz : ‖z‖=(1+s)/2) :
    ‖((s:ℂ)-z)/(1-z)‖≤1 := by
  have re := (Complex.re_le_norm z).trans_eq hz
  have ne : (1:ℂ)-z ≠ 0 := by
    intro he; rw [←sub_eq_zero.mp he,norm_one] at hz; linarith only [hz,hu]
  rw [norm_div,div_le_one (norm_pos_iff.mpr ne)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im,zero_sub,neg_mul_neg]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu.le) (show 0≤1+s-2*z.re by linarith only [re])]

theorem radial_coeff_bound {s : ℝ} (hs : 0<s) (hu : s<1) (r n : ℕ) :
    ‖radialCoeff s r n‖ ≤ ((1+s)/2)⁻¹^n := by
  have h := cauchy_bound (show 0<(1+s)/2 by positivity)
    ((radial_diff s r).mono (closedBall_subset_ball (by linarith only [hu] : (1+s)/2<1)))
    (fun z hz => show ‖radialMap s r z‖ ≤ 1 by
      rw [radialMap,norm_pow]; exact pow_le_one₀ (norm_nonneg _) (radial_disk hu hz)) n
  simpa only [radialCoeff,one_mul] using h

theorem radial_ratio {s : ℝ} (hs : 0<s) (hu : s<1) :
    radialScale s/((1+s)/2) ≤ Real.sqrt (1/2) := by
  have ss := Real.sq_sqrt (mul_nonneg hs.le (sub_nonneg.mpr hu.le))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (by positivity : 0<((1+s)/2)^2)]
  unfold radialScale
  nlinarith only [ss,sq_nonneg (3*s-1)]

private theorem scale_nonneg (s : ℝ) : 0 ≤ radialScale s := Real.sqrt_nonneg _

private theorem radial_half (s : ℝ) : radialScale s≤1/2 := by
  unfold radialScale
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num,by nlinarith only [sq_nonneg (2*s-1)]⟩

theorem radial_series {s V : ℝ} (hs : 0<s) (hu : s<1) (V0 : 0≤V) (V1 : V≤1) (r : ℕ) :
    HasSum (fun n => radialCoeff s r n * ((V*radialScale s : ℝ):ℂ)^n)
      (radialMap s r ((V*radialScale s : ℝ):ℂ)) := by
  have small : ‖((V*radialScale s:ℝ):ℂ)‖<1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg V0 (scale_nonneg _))]
    exact ((mul_le_of_le_one_left (scale_nonneg _) V1).trans (radial_half s)).trans_lt (by norm_num)
  apply (Complex.hasSum_taylorSeries_on_ball (radial_diff s r) (mem_ball_zero_iff.mpr small)).congr_fun
  intro n; simp only [sub_zero,smul_eq_mul,radialCoeff,div_eq_mul_inv]; ring

theorem radial_term_bound {s V : ℝ} (hs : 0<s) (hu : s<1) (V0 : 0≤V) (r n : ℕ) :
    ‖radialCoeff s r n * ((V*radialScale s:ℝ):ℂ)^n‖ ≤ (V*Real.sqrt (1/2))^n := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg V0 (scale_nonneg _))]
  have h := mul_le_mul_of_nonneg_right (radial_coeff_bound hs hu r n) (pow_nonneg (mul_nonneg V0 (scale_nonneg s)) n)
  refine h.trans ?_
  rw [←mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (by positivity)) (mul_nonneg V0 (scale_nonneg s)))
  have hh := mul_le_mul_of_nonneg_left (radial_ratio hs hu) V0
  convert hh using 1 <;> ring

/-- The omitted radial modes of one orientation of the root message,
uniformly in the requested output moment, including order 8192. -/
theorem radial_tail {s V : ℝ} (hs : 0<s) (hu : s<1) (V0 : 0≤V) (V1 : V≤1) (r N : ℕ) :
    ‖radialMap s r ((V*radialScale s:ℝ):ℂ)-
      ∑ n ∈ Finset.range (N+1), radialCoeff s r n*((V*radialScale s:ℝ):ℂ)^n‖ ≤
      4*(Real.sqrt (1/2))^N*V^N := by
  let q := Real.sqrt (1/2)
  let term (n : ℕ) := radialCoeff s r n*((V*radialScale s:ℝ):ℂ)^n
  have q0 : 0≤q := Real.sqrt_nonneg _
  have qu : q≤3/4 := by apply (Real.sqrt_le_iff).mpr; norm_num
  have qq : V*q≤q := mul_le_of_le_one_left q0 V1
  have hq := hasSum_geometric_of_lt_one (mul_nonneg V0 q0) (show V*q<1 by linarith only [qq,qu])
  have ts := (hasSum_nat_add_iff' (N+1)).mpr (radial_series hs hu V0 V1 r)
  change ‖_‖ ≤ _
  rw [←ts.tsum_eq]
  have geo : HasSum (fun j : ℕ => (V*q)^(j+(N+1))) ((V*q)^(N+1)*(1-V*q)⁻¹) :=
    (hq.mul_left ((V*q)^(N+1))).congr_fun fun j => by rw [pow_add]; ring
  have sm := geo.summable.of_nonneg_of_le (fun j => norm_nonneg (term (j+(N+1))))
    (fun j => radial_term_bound hs hu V0 r (j+(N+1)))
  have bound := (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum
    (fun j => radial_term_bound hs hu V0 r (j+(N+1))) geo.summable).trans_eq geo.tsum_eq)
  refine bound.trans ?_
  have rat : (V*q)*(1-V*q)⁻¹ ≤ 4 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (show 0<1-V*q by linarith only [qq,qu])]
    linarith only [qq,qu]
  rw [pow_succ,mul_assoc]
  exact (mul_le_mul_of_nonneg_left rat (pow_nonneg (mul_nonneg V0 q0) _)).trans_eq (by rw [mul_pow]; ring)

end SurveyPropagation.Fourier
