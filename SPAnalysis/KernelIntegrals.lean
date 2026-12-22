module
public import SPAnalysis.Spatial
import all SPAnalysis.Spatial
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Complex
open scoped BigOperators Topology ComplexConjugate FourierTransform

namespace SurveyPropagation.Fourier

theorem density_even (n : ℕ) (t : ℝ) : density n (-t) = density n t := by
  have e : node n (-t) = conj (node n t) := by apply Complex.ext <;> simp [node]
  simp [density,e,Complex.Gamma_conj]

theorem density_continuous (n : ℕ) (hn : 0 < n) : Continuous (density n) := by
  have cn : Continuous (node n) := by
    have eqn : node n = fun t : ℝ => (((n:ℝ)/2:ℝ):ℂ) + (t:ℂ)*I := by
      funext t; apply Complex.ext <;> simp [node]
    rw [eqn]; fun_prop
  have cg : Continuous (fun t => Gamma (node n t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.differentiableAt_Gamma _ _).continuousAt.comp cn.continuousAt
    intro j eqn
    have hp := congrArg Complex.re eqn
    simp [node] at hp
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) j]
  exact (continuous_const.mul (cg.norm.pow 2)).div_const _

private theorem of_even {f : ℝ → ℝ} (even : ∀ t, f (-t) = f t)
    (hi : IntegrableOn f (Ioi 0)) : Integrable f := by
  rw [←integrableOn_univ,←@Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hi⟩
  rw [←(Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def,neg_preimage,neg_Iio,neg_zero,even] using hi

private theorem exp_weight (h : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^h * Real.exp (-b*t)) (Ioi 0) := by
  simpa only [Real.rpow_natCast,Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (h:ℝ)) (p := 1) (b := b)
      (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by norm_num) hb

private theorem g_one_bound (t : ℝ) : density 1 t ≤ 4*Real.exp (-(Real.pi*t)) := by
  rw [density_one,Real.exp_neg]
  have pos := Real.cosh_pos (Real.pi*t)
  have ln : Real.exp (Real.pi*t) ≤ 2*Real.cosh (Real.pi*t) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi*t))]
  rw [div_le_iff₀ pos]
  field_simp [Real.exp_pos (Real.pi*t)] at *
  linarith only [ln]

private theorem g_two_bound {t : ℝ} (ht : 1 ≤ t) :
    density 2 t ≤ 4*t*Real.exp (-(Real.pi*t)) := by
  have tp : 0 < t := by linarith
  have y : 1 ≤ Real.pi*t := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) Real.pi_pos.le, Real.pi_gt_three]
  have hz : node 0 t ≠ 0 := by intro e; have hh := congrArg Complex.im e; simpa [node,tp.ne'] using hh
  have calcD : density 2 t = t/Real.sinh (Real.pi*t) := by
    have u := density_step 0 t hz
    rw [density_zero tp] at u
    norm_num at u
    rw [u]
    field_simp
  rw [calcD,Real.exp_neg]
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos tp)
  have ep : 2 ≤ Real.exp (Real.pi*t) := by linarith [Real.add_one_le_exp (Real.pi*t)]
  have en : Real.exp (-(Real.pi*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply (div_le_iff₀ hs).mpr
  rw [Real.sinh_eq]
  field_simp [Real.exp_pos (Real.pi*t)]
  rw [mul_comm t Real.pi]
  linarith only [ep,en]

/-- All polynomial moments of each positive-mode spectral density are
integrable. The proof uses the gamma recurrence only after the base modes. -/
theorem weighted_density_pos_integrable (n h : ℕ) (hn : 0 < n) :
    IntegrableOn (fun t : ℝ => t^h*density n t) (Ioi 0) := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    have cm := (continuous_id.pow h).mul (density_continuous n hn)
    by_cases n1 : n=1
    · subst n
      apply ((exp_weight h Real.pi_pos).const_mul 4).mono' cm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have tc : 0 ≤ t^h := pow_nonneg ht.le _
      simp only [id_eq]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg tc (density_nonneg 1 t))]
      have v := mul_le_mul_of_nonneg_left (g_one_bound t) tc
      convert v using 1 <;> ring
    by_cases n2 : n=2
    · subst n
      have near : IntegrableOn (fun t : ℝ => t^h*density 2 t) (Icc 0 1) := cm.integrableOn_Icc
      have far : IntegrableOn (fun t : ℝ => t^h*density 2 t) (Ioi 1) := by
        apply (((exp_weight (h+1) Real.pi_pos).mono_set
          (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).const_mul 4).mono' cm.aestronglyMeasurable
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with t ht
        have tc : 0 ≤ t^h := pow_nonneg (by linarith [show (1:ℝ)<t from ht]) _
        simp only [id_eq]
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg tc (density_nonneg 2 t))]
        convert mul_le_mul_of_nonneg_left (g_two_bound ht.le) tc using 1 <;> ring
      apply (near.union far).mono_set
      intro t ht
      by_cases upper : t ≤ 1
      · exact Or.inl ⟨ht.le,upper⟩
      · exact Or.inr (lt_of_not_ge upper)
    let j := n-2
    have je : n=j+2 := by dsimp [j]; omega
    have jp : 0 < j := by dsimp [j]; omega
    have jl : j < n := by dsimp [j]; omega
    have jh := ih j jl h jp
    have jh' := ih j jl (h+2) jp
    have sum := ((jh.const_mul (((j:ℝ)/2)^2)).add jh').div_const (((j:ℝ)+1)*((j:ℝ)+2))
    apply IntegrableOn.congr_fun sum _ measurableSet_Ioi
    intro t _
    have nz : node j t ≠ 0 := by
      intro e
      have hp := congrArg Complex.re e
      have pos : (0:ℝ) < j := by exact_mod_cast jp
      simp [node] at hp; linarith
    simp only [Pi.add_apply]
    rw [je,density_step j t nz,pow_add]
    ring

theorem weighted_density_integrable (n h : ℕ) (hn : 0 < n) :
    Integrable (fun t : ℝ => |t|^h*density n t) := by
  apply of_even (fun t => by simp [density_even])
  apply (weighted_density_pos_integrable n h hn).congr_fun _ measurableSet_Ioi
  intro t ht
  simp only [abs_of_nonneg (show 0 < t from ht).le]

private def spatial (m : ℕ) (y : ℝ) : ℂ :=
  ((((2*Real.cosh (y/2))⁻¹:ℝ):ℂ)^(m+1))/((m:ℂ)+1)

private theorem spatial_continuous (m : ℕ) : Continuous (spatial m) := by
  unfold spatial
  fun_prop (disch := intro y; positivity)

private theorem spatial_integrable (m : ℕ) : Integrable (spatial m) := by
  have maj : Integrable (fun y : ℝ => Real.exp (-(1/2)*|y|)) := by
    apply of_even (fun y => by simp)
    have he := exp_weight 0 (b := 1/2) (by norm_num)
    apply he.congr_fun _ measurableSet_Ioi
    intro t ht
    simp [abs_of_nonneg (show 0 < t from ht).le]
  apply maj.mono' (spatial_continuous m).aestronglyMeasurable
  apply ae_of_all
  intro y
  let s := (2*Real.cosh (y/2))⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have h1 : s ≤ 1 := by
    dsimp [s]; rw [inv_le_one₀ (by positivity)]; linarith [Real.one_le_cosh (y/2)]
  have exp_le : Real.exp (|y|/2) ≤ 2*Real.cosh (y/2) := by
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy,Real.cosh_eq]; linarith [Real.exp_pos (-(y/2))]
    · rw [abs_of_neg (lt_of_not_ge hy),neg_div,Real.cosh_eq]; linarith [Real.exp_pos (y/2)]
  change ‖(s:ℂ)^(m+1)/((m:ℂ)+1)‖ ≤ _
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have d : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [d]
  calc s^(m+1)/((m:ℝ)+1) ≤ s^(m+1) := div_le_self (pow_nonneg hs.le _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
       _ ≤ s := by simpa only [pow_one] using pow_le_pow_of_le_one hs.le h1 (Nat.succ_pos m)
       _ ≤ Real.exp (-(1/2)*|y|) := by
         rw [show -(1/2:ℝ)*|y|=-(|y|/2) by ring,Real.exp_neg]
         exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr exp_le

private theorem innerReal (u w : ℝ) : inner ℝ u w = w*u := rfl

private theorem fourier_spatial (m : ℕ) (w : ℝ) :
    𝓕 (spatial m) w = ((Real.pi:ℂ)/2)*(density (m+1) (2*Real.pi*w):ℂ) := by
  rw [Real.fourierIntegral_eq']
  have h := positive_mode_transform m (-(2*Real.pi*w))
  rw [density_even] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [spatial,smul_eq_mul,innerReal]
  rw [show -2*Real.pi*(w*u) = -(2*Real.pi*w)*u by ring]
  ring

/-- Fourier inversion at every real field difference. The angular-frequency
integral is over the real line; the half-line has half this value by symmetry. -/
theorem positive_density_reconstruction (m : ℕ) (y : ℝ) :
    (∫ t : ℝ, density (m+1) t*Real.cos (t*y)) =
      4*(2*Real.cosh (y/2))⁻¹^(m+1)/((m:ℝ)+1) := by
  let n := m+1
  have hi : Integrable (density n) := by
    simpa using weighted_density_integrable n 0 (Nat.succ_pos m)
  have ft : Integrable (𝓕 (spatial m)) := by
    have eqn := funext (fourier_spatial m)
    rw [eqn]
    exact ((hi.comp_mul_left' (show 2*Real.pi ≠ 0 by positivity)).ofReal).const_mul _
  have inv := (spatial_integrable m).fourier_inversion ft ((spatial_continuous m).continuousAt (x := y))
  let F (t : ℝ) := Complex.exp (((t*y:ℝ):ℂ)*I)*(density n t:ℂ)
  have fi : Integrable F := by
    apply hi.norm.mono' (by dsimp [F]; fun_prop (disch := exact (density_continuous _ (Nat.succ_pos m)).aestronglyMeasurable))
    apply ae_of_all
    intro t
    simp [F,Complex.norm_exp]
  have sc : (∫ t : ℝ, F ((2*Real.pi)*t)) = |(2*Real.pi)⁻¹| • (∫ t : ℝ, F t) :=
    MeasureTheory.Measure.integral_comp_mul_left F _
  rw [Real.fourierIntegralInv_eq'] at inv
  have ii : (∫ t : ℝ, Complex.exp (((2*Real.pi*(y*t):ℝ):ℂ)*I) • 𝓕 (spatial m) t)
      = ((Real.pi:ℂ)/2)*(∫ t : ℝ, F ((2*Real.pi)*t)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [fourier_spatial]
    simp only [F,smul_eq_mul,n]
    rw [show 2*Real.pi*(y*t)=(2*Real.pi*t)*y by ring]
    ring
  simp only [innerReal] at inv
  rw [ii,sc,abs_of_pos (by positivity),Complex.real_smul] at inv
  have normalized : (∫ t, F t) = 4*spatial m y := by
    push_cast at inv
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at inv
    linear_combination inv
  have realval := congrArg Complex.re normalized
  have re_integral : (∫ t : ℝ, (F t).re) = (∫ t : ℝ, F t).re := integral_re fi
  rw [←re_integral] at realval
  have rr (t : ℝ) : (F t).re = density n t*Real.cos (t*y) := by
    simp [F,Complex.exp_re,Complex.mul_re,mul_comm]
  simp_rw [rr] at realval
  have real_spatial : spatial m y =
      ((2*Real.cosh (y/2))⁻¹^(m+1)/((m:ℝ)+1):ℝ) := by
    unfold spatial
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [real_spatial] at realval
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re] at realval
  rw [realval]
  ring

end SurveyPropagation.Fourier
