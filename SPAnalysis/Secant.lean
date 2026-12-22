module
public import SPAnalysis.Moments
import all SPAnalysis.Moments
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section


noncomputable section
open Set MeasureTheory

namespace SurveyPropagation

private theorem square_le_exp {v : ℝ} (hv : 0 ≤ v) : v^2 ≤ Real.exp v := by
  have hh := Real.quadratic_le_exp_of_nonneg (show 0 ≤ v/2 by linarith)
  have h : v ≤ Real.exp (v/2) := by nlinarith [sq_nonneg (v/2-1)]
  have h2 := pow_le_pow_left₀ hv h 2
  rwa [sq (Real.exp _), ← Real.exp_add, add_halves] at h2

private theorem exp_curvature {p i s y : ℝ} (hp : p < i) (his : i ≤ s) (hy : 0 ≤ y) :
    y^2*Real.exp (-y*s) ≤ Real.exp (-y*p)/(i-p)^2 := by
  have hd := sub_pos.mpr hp
  have h := square_le_exp (mul_nonneg hd.le hy)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-y*s))
  rw [← Real.exp_add] at h'
  have hs : (i-p)*y + (-y*s) ≤ -y*p := by nlinarith [mul_nonneg (sub_nonneg.mpr his) hy]
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  calc _ = ((i-p)*y)^2*Real.exp (-y*s) := by ring
       _ ≤ _ := h'.trans (Real.exp_le_exp.mpr hs)

private theorem secant_combine {f : ℝ → ℝ} {i h j : ℝ} (hi : i ≤ h) (hj : h ≤ j) (hij : i < j)
    (hc : ConvexOn ℝ (Icc i j) f) :
    (j-i)*f h ≤ (j-h)*f i+(h-i)*f j := by
  have hd := sub_pos.mpr hij
  have ha : 0 ≤ (j-h)/(j-i) := div_nonneg (sub_nonneg.mpr hj) hd.le
  have hb : 0 ≤ (h-i)/(j-i) := div_nonneg (sub_nonneg.mpr hi) hd.le
  have he : (j-h)/(j-i)+(h-i)/(j-i)=1 := by field_simp; ring
  have hc' := hc.2 (show i ∈ Icc i j from ⟨le_rfl,hij.le⟩) (show j ∈ Icc i j from ⟨hij.le,le_rfl⟩) ha hb he
  simp only [smul_eq_mul] at hc'
  rw [show (j-h)/(j-i)*i+(h-i)/(j-i)*j=h by field_simp; ring] at hc'
  have q := mul_le_mul_of_nonneg_left hc' hd.le
  convert q using 1
  field_simp

/-- The interpolation error uses the earlier moment p. The bound holds
for an arbitrary law, before any finite panel constraints are imposed. -/
theorem moment_secant (x : Law) {p i h j : ℕ} (hp : p < i) (hi : i ≤ h) (hj : h ≤ j) (hij : i < j) :
    let diff := ((j:ℝ)-h)*moment x i + ((h:ℝ)-i)*moment x j - ((j:ℝ)-i)*moment x h
    0 ≤ diff ∧ diff ≤ ((j:ℝ)-i)*((h:ℝ)-i)*((j:ℝ)-h)/(2*((i:ℝ)-p)^2)*moment x p := by
  have pp : (p:ℝ) < i := by exact_mod_cast hp
  have hh : (i:ℝ) ≤ h := by exact_mod_cast hi
  have jj : (h:ℝ) ≤ j := by exact_mod_cast hj
  have ij : (i:ℝ) < j := by exact_mod_cast hij
  let a := (j:ℝ)-h
  let b := (h:ℝ)-i
  let d := (j:ℝ)-i
  let K := d*b*a/(2*((i:ℝ)-p)^2)
  let f (r : Message) := a*(r:ℝ)^i+b*(r:ℝ)^j-d*(r:ℝ)^h
  have pt (r : Message) : 0 ≤ f r ∧ f r ≤ K*(r:ℝ)^p := by
    by_cases zero : (r:ℝ)=0
    · have ii : i ≠ 0 := by omega
      have hh' : h ≠ 0 := by omega
      have jj' : j ≠ 0 := by omega
      have hK : 0 ≤ K := by
        exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ij.le) (sub_nonneg.mpr hh)) (sub_nonneg.mpr jj)) (by positivity)
      simp only [f, zero, zero_pow ii,zero_pow hh',zero_pow jj',mul_zero,add_zero,sub_zero, le_refl, true_and]
      exact mul_nonneg hK (pow_nonneg (by norm_num) _)
    let y := -Real.log (r:ℝ)
    have hy : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos r.2.1 r.2.2.le)
    let P (s : ℝ) := Real.exp (-y*s)
    let M := P p/((i:ℝ)-p)^2
    have atNat (n : ℕ) : P n = (r:ℝ)^n := by
      unfold P y
      rw [neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (lt_of_le_of_ne r.2.1 (Ne.symm zero))]
    have Pd (u : ℝ) : HasDerivAt P ((-y)*P u) u := by
      simpa [P,mul_comm] using (((hasDerivAt_id u).const_mul (-y)).exp)
    have Pdd (u : ℝ) : HasDerivAt (fun s => (-y)*P s) (y^2*P u) u := by
      convert (Pd u).const_mul (-y) using 1; ring
    have convP : ConvexOn ℝ (Icc (i:ℝ) j) P := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (by unfold P; fun_prop) (fun u _ => (Pd u).hasDerivWithinAt) (fun u _ => (Pdd u).hasDerivWithinAt)
      (fun u _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    let G (u : ℝ) := M/2*u^2-P u
    have Gd (u : ℝ) : HasDerivAt G (M*u-(-y)*P u) u := by
      convert (((hasDerivAt_pow 2 u).const_mul (M/2)).sub (Pd u)) using 1; simp; ring
    have Gdd (u : ℝ) : HasDerivAt (fun s => M*s-(-y)*P s) (M-y^2*P u) u := by
      simpa only [id_eq, mul_one, Pi.sub_apply] using! (((hasDerivAt_id u).const_mul M).sub (Pdd u))
    have convG : ConvexOn ℝ (Icc (i:ℝ) j) G := by
      apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (hf := fun u _ => (Gd u).continuousAt.continuousWithinAt)
        (fun u _ => (Gd u).hasDerivWithinAt) (fun u _ => (Gdd u).hasDerivWithinAt)
      intro u hu
      exact sub_nonneg.mpr (exp_curvature pp (interior_subset hu).1 hy)
    have low := secant_combine hh jj ij convP
    have high := secant_combine hh jj ij convG
    change 0 ≤ a*(r:ℝ)^i+b*(r:ℝ)^j-d*(r:ℝ)^h ∧ _
    simp only [G] at high
    simp only [atNat] at low high
    constructor
    · dsimp [a,b,d]; linarith only [low]
    · change _ ≤ d*b*a/(2*((i:ℝ)-p)^2)*(r:ℝ)^p
      have kM : d*b*a/(2*((i:ℝ)-p)^2)*(r:ℝ)^p = d*b*a*M/2 := by dsimp [M]; rw [atNat]; field_simp [(sub_pos.mpr pp).ne']
      rw [kM]
      dsimp [f,a,b,d]
      linarith only [high]
  have ia := ((integrable_monomial x i).const_mul a).add ((integrable_monomial x j).const_mul b)
  have ib := (integrable_monomial x h).const_mul d
  have ev : (∫ r, f r ∂(x : Measure Message))=a*moment x i+b*moment x j-d*moment x h := by
    unfold f
    rw [integral_sub (f := fun r : Message => a*(r:ℝ)^i+b*(r:ℝ)^j) (g := fun r : Message => d*(r:ℝ)^h) ia ib, integral_add ((integrable_monomial x i).const_mul a) ((integrable_monomial x j).const_mul b)]
    simp only [integral_const_mul,moment]
  have lo : 0 ≤ ∫ r, f r ∂(x : Measure Message) := integral_nonneg fun r => (pt r).1
  have up := integral_mono (ia.sub ib) ((integrable_monomial x p).const_mul K) fun r => (pt r).2
  change (∫ r, f r ∂(x : Measure Message)) ≤ ∫ r, K*(r:ℝ)^p ∂(x : Measure Message) at up
  rw [ev,integral_const_mul] at up
  exact ⟨ev ▸ lo,up⟩

end SurveyPropagation
