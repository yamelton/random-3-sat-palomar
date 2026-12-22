module
public import SPAnalysis.Checker
import all SPAnalysis.Checker
public import GlobalAudit.Spectral
import all GlobalAudit.Spectral
public import SPAnalysis.Spectral
import all SPAnalysis.Spectral
public import SPAnalysis.Products
import all SPAnalysis.Products
public import Init.Data.Range.Lemmas
public import SPAnalysis.Inverse
import all SPAnalysis.Inverse
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
set_option backward.do.legacy true


noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

private theorem logCost_sq_integrable (w : Law) (hi : finiteInverse w) :
    Integrable (fun r => (logCost r)^2) (w : Measure Message) := by
  have hm : Measurable (fun r : Message => (logCost r)^2) := by unfold logCost; fun_prop
  apply (hi.const_mul 2).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro r
  have hpos := sub_pos.mpr r.2.2
  have h0 : 0 ≤ logCost r := neg_nonneg.mpr (Real.log_nonpos hpos.le (sub_le_self _ r.2.1))
  have h := Real.quadratic_le_exp_of_nonneg h0
  have he : Real.exp (logCost r) = (1-(r:ℝ))⁻¹ := by
    rw [logCost, Real.exp_neg, Real.exp_log hpos]
  rw [he] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith

/-- The quadratic correction makes every normalized Fourier mode convex as a
function of frequency. The curvature charge is independent of the mode. -/
private theorem cos_secant (a y l r s : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    a*Real.cos (((1-s)*l+s*r)*y) ≤
    (1-s)*(a*Real.cos (l*y))+s*(a*Real.cos (r*y))+
    (r-l)^2/8*y^2 := by
  let F (u : ℝ) := a * Real.cos (u*y) + y^2/2*u^2
  let F' (u : ℝ) := a*(-Real.sin (u*y)*y)+y^2*u
  have Fder (u : ℝ) : HasDerivAt F (F' u) u := by
    have cosd := (((hasDerivAt_id u).mul_const y).cos).const_mul a
    have quadd := (hasDerivAt_pow 2 u).const_mul (y^2/2)
    convert! cosd.add quadd using 1; simp [F']; ring
  have Fder' (u : ℝ) : HasDerivAt F' (y^2*(1-a*Real.cos (u*y))) u := by
    have sind := (((((hasDerivAt_id u).mul_const y).sin).neg).mul_const y).const_mul a
    convert! sind.add ((hasDerivAt_id u).const_mul (y^2)) using 1; simp; ring
  have hc : ConvexOn ℝ univ F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_univ)
      (hf := fun u _ => (Fder u).continuousAt.continuousWithinAt)
      (fun u _ => (Fder u).hasDerivWithinAt) (fun u _ => (Fder' u).hasDerivWithinAt)
    intro u _
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left (Real.cos_le_one (u*y)) ha).trans (by simpa only [mul_one] using ha')))
  have hs0 : 0 ≤ 1-s := sub_nonneg.mpr hs'
  have h := hc.2 (show l ∈ univ from mem_univ _) (show r ∈ univ from mem_univ _)
    hs0 hs (show 1-s+s=1 by ring)
  simp only [F, smul_eq_mul] at h
  have e : (1-s)*(y^2/2*l^2)+s*(y^2/2*r^2)-y^2/2*((1-s)*l+s*r)^2 =
    (r-l)^2/8*y^2 - (s-1/2)^2*((r-l)^2*y^2)/2 := by ring
  have hpos : 0 ≤ (s-1/2)^2*((r-l)^2*y^2)/2 := by positivity
  linarith only [h,e,hpos]

private def transform (n : ℕ) (t : ℝ) (w : Law) : ℝ :=
  (∫ p, mark (node n t) p ∂(w : Measure Message)).re

private theorem mark_real (n : ℕ) (t : ℝ) (p : Message) :
    (mark (node n t) p).re =
    Real.exp (-((n:ℝ)/2)*logCost p) * Real.cos (t*logCost p) := by
  simp [mark, node, logCost, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem mark_integrable (n : ℕ) (t : ℝ) (w : Law) :
    Integrable (mark (node n t)) (w : Measure Message) := by
  have hm : Measurable (mark (node n t)) := by unfold mark; fun_prop
  apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun p => norm_mode_le_one (z := node n t)
    (show 0 ≤ (n:ℝ)/2 by positivity) (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)

/-- For the actual warning transform used by the spectral verifier, the
larger value at either end of a frequency cell plus the published mesh
error is an upper enclosure throughout that cell. -/
theorem transform_frequency_cell (n : ℕ) (w : Law) (hi : finiteInverse w)
    {l t r : ℝ} (hl : l ≤ t) (hr : t ≤ r) (hlr : l < r) :
    (∫ p, mark (node n t) p ∂(w : Measure Message)).re ≤
      max (∫ p, mark (node n l) p ∂(w : Measure Message)).re
          (∫ p, mark (node n r) p ∂(w : Measure Message)).re +
      (r-l)^2/8 * ∫ p, (logCost p)^2 ∂(w : Measure Message) := by
  let s := (t-l)/(r-l)
  have h : 0 < r-l := sub_pos.mpr hlr
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hl) h.le
  have s1 : s ≤ 1 := (div_le_one h).mpr (sub_le_sub_right hr _)
  have at_t : (1-s)*l+s*r=t := by dsimp [s]; field_simp; ring
  let val (u : ℝ) (p : Message) := (mark (node n u) p).re
  have integ (u : ℝ) : Integrable (val u) (w : Measure Message) := (mark_integrable n u w).re
  have fmean (u : ℝ) : (∫ p, val u p ∂(w : Measure Message)) =
    (∫ p, mark (node n u) p ∂(w : Measure Message)).re := integral_re (mark_integrable n u w)
  have bound (p : Message) : val t p ≤ (1-s)*val l p + s*val r p + (r-l)^2/8*(logCost p)^2 := by
    dsimp [val]; simp_rw [mark_real]
    let a := Real.exp (-((n:ℝ)/2)*logCost p)
    have hy : 0 ≤ logCost p := neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr p.2.2).le (sub_le_self _ p.2.1))
    have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hy)
    simpa only [at_t] using cos_secant a (logCost p) l r s (Real.exp_pos _).le ha s0 s1
  let μ : Measure Message := w
  have i₁ := (integ l).const_mul (1-s)
  have i₂ := (integ r).const_mul s
  have i₃ := (logCost_sq_integrable w hi).const_mul ((r-l)^2/8)
  have res := integral_mono (integ t) ((i₁.add i₂).add i₃) bound
  change (∫ p, val t p ∂μ) ≤ ∫ p, (1-s)*val l p+s*val r p+(r-l)^2/8*(logCost p)^2 ∂μ at res
  unfold μ at res
  rw [integral_add (f := fun p => (1-s)*val l p+s*val r p) (g := fun p => (r-l)^2/8*(logCost p)^2) (i₁.add i₂) i₃, integral_add i₁ i₂] at res
  simp only [integral_const_mul, fmean] at res
  refine res.trans (add_le_add_left ?_ _)
  let M := max (transform n l w) (transform n r w)
  have L := mul_le_mul_of_nonneg_left (le_max_left (transform n l w) (transform n r w)) (sub_nonneg.mpr s1)
  have R := mul_le_mul_of_nonneg_left (le_max_right (transform n l w) (transform n r w)) s0
  change (1-s)*transform n l w+s*transform n r w ≤ M
  calc _ ≤ (1-s)*M+s*M := add_le_add L R
       _ = _ := by ring

/-- Coefficient of order n+2 in the square of the logarithm series. -/
def logSquareCoeff (n : ℕ) : ℝ :=
  2 * (∑ j ∈ Finset.range (n+1), 1/((j:ℝ)+1)) / ((n:ℝ)+2)

private theorem logSquare_conv (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (1/((j:ℝ)+1))*(1/((↑(n-j):ℝ)+1))) = logSquareCoeff n := by
  let term (i : ℕ) := 1/((i:ℝ)+1)
  have eqsum (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      (1/((j:ℝ)+1))*(1/((↑(n-j):ℝ)+1)) =
        (term j+term (n-j))/((n:ℝ)+2) := by
    have bound := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ n)]
    dsimp [term]; rw [Nat.cast_sub (by omega : j ≤ n)]
    have hn : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have hd : (n:ℝ)-j+1 ≠ 0 := by linarith
    field_simp [hd]
    ring
  rw [Finset.sum_congr rfl eqsum, ← Finset.sum_div, Finset.sum_add_distrib]
  have reflected := Finset.sum_range_reflect term (n+1)
  simp only [Nat.add_sub_cancel] at reflected
  rw [reflected]
  unfold logSquareCoeff term
  ring

private theorem logSquareCoeff_bounds (n : ℕ) : 0 ≤ logSquareCoeff n ∧ logSquareCoeff n ≤ 1 := by
  constructor
  · unfold logSquareCoeff; positivity
  · rw [← logSquare_conv]
    have b (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
        1/((i:ℝ)+1) * (1/((↑(n-i):ℝ)+1)) ≤ 1/((n:ℝ)+1) := by
      have hb := Finset.mem_range.mp hi
      have hn : i ≤ n := by omega
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [Nat.cast_sub hn]
      have hnn : (i:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hnn)]
    calc _ ≤ ∑ _j ∈ Finset.range (n+1), 1/((n:ℝ)+1) := Finset.sum_le_sum b
         _ = 1 := by simp; field_simp

theorem logCost_sq_series (p : Message) :
    HasSum (fun n : ℕ => logSquareCoeff n * (p:ℝ)^(n+2)) ((logCost p)^2) := by
  let f (n : ℕ) := (p:ℝ)^(n+1)/((n:ℝ)+1)
  have hs : HasSum f (logCost p) :=
    Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg p.2.1).trans_lt p.2.2)
  have hh := hasSum_sum_range_mul_of_summable_norm' hs.summable.norm hs.summable hs.summable.norm hs.summable
  simp only [hs.tsum_eq, ←sq] at hh
  apply hh.congr_fun
  intro n
  rw [← logSquare_conv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hb := Finset.mem_range.mp hj
  have hex : j+1+(n-j+1)=n+2 := by omega
  dsimp [f]
  rw [←hex,pow_add]
  ring

/-- The actual second moment in the frequency error of the spectral
checker is the harmonic series in the moments of the original SP law. -/
theorem logCost_warning_sq (x : Law) (hi : finiteInverse x) (m : ℕ) (hm : 0 < m) :
    HasSum (fun n : ℕ => logSquareCoeff n * (moment x (n+2))^m)
    (∫ p, (logCost p)^2 ∂(productLaw m hm x : Measure Message)) := by
  let w := productLaw m hm x
  let f (n : ℕ) (p : Message) := logSquareCoeff n*(p:ℝ)^(n+2)
  have hw := finiteInverse_productLaw m hm x hi
  have intF (n : ℕ) : Integrable (f n) (w : Measure Message) := (integrable_monomial w (n+2)).const_mul _
  have nonneg (n : ℕ) (p : Message) : 0 ≤ f n p :=
    mul_nonneg (logSquareCoeff_bounds n).1 (pow_nonneg p.2.1 _)
  have val (n : ℕ) : (∫ p, f n p ∂(w : Measure Message)) = logSquareCoeff n*moment w (n+2) :=
    integral_const_mul _ _
  have hsum : Summable (fun n : ℕ => ∫ p, ‖f n p‖ ∂(w : Measure Message)) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun n => moment w (n+2))
    · intro n
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (nonneg n _)]
      rw [val]
      exact mul_le_of_le_one_left (integral_nonneg fun p => pow_nonneg p.2.1 _) (logSquareCoeff_bounds n).2
    · exact (summable_nat_add_iff 2).mpr (hasSum_moments w hw).summable
  have he := hasSum_integral_of_summable_integral_norm intF hsum
  have total (p : Message) : (∑' n, f n p) = (logCost p)^2 := (logCost_sq_series p).tsum_eq
  simp_rw [total,val] at he
  simpa only [w,productLaw_moment] using he

/-- Truncating the logarithmic second moment uses exactly the same tail
majorant as the ordinary warning moments. H counts the retained orders
starting with order two. -/
theorem logCost_warning_sq_cutoff (x : Law) (hi : finiteInverse x) (m H : ℕ) (hm : 0 < m) :
    (∫ p, (logCost p)^2 ∂(productLaw m hm x : Measure Message)) ≤
      ∑ j ∈ Finset.range H, logSquareCoeff j * (moment x (j+2))^m +
      ∑' j, (moment x (j+H+2))^m := by
  let w := productLaw m hm x
  have hs := logCost_warning_sq x hi m hm
  have series : Summable (fun h : ℕ => (moment x h)^m) := by
    exact (hasSum_moments w (finiteInverse_productLaw m hm x hi)).summable.congr (fun h => productLaw_moment m hm x h)
  have ts : Summable (fun j => (moment x (j+H+2))^m) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (H+2)).mpr series
  have tail := (hasSum_nat_add_iff' H).mpr hs
  have bd (j : ℕ) : logSquareCoeff (j+H) * (moment x (j+H+2))^m ≤ (moment x (j+H+2))^m :=
    mul_le_of_le_one_left (pow_nonneg (integral_nonneg fun p => pow_nonneg p.2.1 _) _)
      (logSquareCoeff_bounds _).2
  have hh := tail.summable.tsum_le_tsum bd ts
  rw [tail.tsum_eq] at hh
  linarith only [hh]

/-- Nonnegative powers of the warning complement decrease with the mode.
This lets the matrix test bound all modes above its finite cutoff by the
single damping factor at the cutoff and zero frequency. -/
theorem damping_tail (rate : ℝ≥0) (w : Law) {n N : ℕ} (h : N ≤ n) (t : ℝ) :
    damping rate w n t ≤ damping rate w N 0 := by
  refine (damping_frequency rate w n t).2.trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (by positivity)
  change RCLike.re (∫ p, mark (node n 0) p ∂(w : Measure Message)) ≤ RCLike.re (∫ p, mark (node N 0) p ∂(w : Measure Message))
  rw [← integral_re (mark_integrable n 0 w), ← integral_re (mark_integrable N 0 w)]
  apply integral_mono (mark_integrable n 0 w).re (mark_integrable N 0 w).re
  intro p
  change (mark (node n 0) p).re ≤ (mark (node N 0) p).re
  simp only [mark_real,zero_mul,Real.cos_zero,mul_one]
  have hlog : 0 ≤ logCost p := neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr p.2.2).le (sub_le_self _ p.2.1))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (by gcongr)) hlog)

/-- Fixed-input damping is nonincreasing and convex in the intensity.
These pointwise reductions give the density endpoint comparisons used
by the small-k matrix tests for every fixed possible input law. -/
theorem damping_rate_antitone (w : Law) (n : ℕ) (t : ℝ) :
    Antitone (fun rate => damping rate w n t) := by
  intro a b hab
  have nonpos := Real.exp_le_one_iff.mp (damping_le_one 1 w n t)
  simp only [NNReal.coe_one,mul_one] at nonpos
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ b from hab) (by norm_num))
    (by linarith only [nonpos])

theorem damping_rate_convex (w : Law) (n : ℕ) (t : ℝ) (a b : ℝ≥0) (u v : ℝ≥0)
    (huv : u+v=1) :
    damping (u*a+v*b) w n t ≤ (u:ℝ)*damping a w n t+(v:ℝ)*damping b w n t := by
  let c := 2*((∫ p, mark (node n t) p ∂(w : Measure Message)).re-1)
  have uv : (u:ℝ)+(v:ℝ)=1 := by exact_mod_cast huv
  have hh := convexOn_exp.2 (show (a:ℝ)*c ∈ univ from mem_univ _)
    (show (b:ℝ)*c ∈ univ from mem_univ _) u.2 v.2 uv
  simp only [smul_eq_mul] at hh
  unfold damping
  push_cast
  dsimp [c] at hh
  convert! hh using 1 <;> ring_nf

/-- The rate-interpolation loss for the two endpoint tests at k=5. -/
theorem rate_interpolation_loss {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((1-s)*a+s*b)*((1-s)/a+s/b) ≤ (a+b)^2/(4*a*b) := by
  have hden : 0 < 4*a*b := by positivity
  apply (le_div_iff₀ hden).mpr
  have e : (a+b)^2 - ((1-s)*a+s*b)*((1-s)/a+s/b)*(4*a*b) =
      (a-b)^2*(2*s-1)^2 := by field_simp; ring
  linarith only [e,mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (2*s-1))]

/-- Apply the two endpoint quadratic-form bounds to any nonnegative
test weight on the Fourier modes and frequencies. Taking the density
measure to be g_n(t)dt and the weight to be a squared feature gives
the norm interpolation step of the k=5 spectral test. -/
theorem damping_integral_between {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (w : Law) (n : E → ℕ) (t g : E → ℝ)
    (hg : ∀ z, 0 ≤ g z) {a b u v : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (huv : u+v=1) {q : ℝ} (hq : 0 ≤ q)
    (hI : ∀ r, Integrable (fun z => damping r w (n z) (t z)*g z) μ)
    (atA : (a:ℝ) * (∫ z, damping a w (n z) (t z)*g z ∂μ) ≤ q)
    (atB : (b:ℝ) * (∫ z, damping b w (n z) (t z)*g z ∂μ) ≤ q) :
    (↑(u*a+v*b):ℝ) * (∫ z, damping (u*a+v*b) w (n z) (t z)*g z ∂μ) ≤
    (a+b:ℝ)^2/(4*(a:ℝ)*b) * q := by
  let F (r : ℝ≥0) (z : E) := damping r w (n z) (t z)*g z
  have e : (u:ℝ)=1-(v:ℝ) := by
    have h : (u:ℝ)+(v:ℝ)=1 := by exact_mod_cast huv
    linarith
  have u0 : 0 ≤ (u:ℝ) := u.2
  have v0 : 0 ≤ (v:ℝ) := v.2
  have a0 : 0 < (a:ℝ) := ha
  have b0 : 0 < (b:ℝ) := hb
  have bounded (z : E) : F (u*a+v*b) z ≤ (u:ℝ)*F a z+(v:ℝ)*F b z := by
    have h := mul_le_mul_of_nonneg_right (damping_rate_convex w (n z) (t z) a b u v huv) (hg z)
    dsimp [F]; linarith only [h]
  have aux := integral_mono (hI (u*a+v*b)) (((hI a).const_mul (u:ℝ)).add ((hI b).const_mul (v:ℝ))) bounded
  change (∫ z, F (u*a+v*b) z ∂μ) ≤ ∫ z, (u:ℝ)*F a z+(v:ℝ)*F b z ∂μ at aux
  rw [integral_add (f := fun z => (u:ℝ)*F a z) (g := fun z => (v:ℝ)*F b z)
    ((hI a).const_mul _) ((hI b).const_mul _), integral_const_mul, integral_const_mul] at aux
  have L : (∫ z, F a z ∂μ) ≤ q/a := (le_div_iff₀ a0).mpr (by simpa [F,mul_comm] using atA)
  have R : (∫ z, F b z ∂μ) ≤ q/b := (le_div_iff₀ b0).mpr (by simpa [F,mul_comm] using atB)
  have both := aux.trans (add_le_add (mul_le_mul_of_nonneg_left L u0) (mul_le_mul_of_nonneg_left R v0))
  change (↑(u*a+v*b):ℝ) * (∫ z, F (u*a+v*b) z ∂μ) ≤ _
  refine (mul_le_mul_of_nonneg_left both (by positivity : 0 ≤ (↑(u*a+v*b):ℝ))).trans ?_
  push_cast
  rw [e]
  calc _ = (((1-(v:ℝ))*(a:ℝ)+v*b)*((1-(v:ℝ))/(a:ℝ)+v/b))*q := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (rate_interpolation_loss a0 b0) hq

end SurveyPropagation.Fourier
namespace SPA.I

/-- The actual outward-rounded positive reciprocal used in elimination. -/
theorem contains_recipPos {a : I} {x : ℝ} (hx : a.Contains x) (hlo : 0 < a.lo) :
    (recipPos a).Contains x⁻¹ := by
  have hi : 0 < a.hi := hlo.trans_le (of_decide_eq_true (valid_of_contains hx))
  have hlow : 0 < a.lower := div_pos (by exact_mod_cast hlo) unit_pos
  have hr : 0 < (a.hi:ℝ) := by exact_mod_cast hi
  have hl : 0 < (a.lo:ℝ) := by exact_mod_cast hlo
  have up : a.upper⁻¹ ≤ x⁻¹ := inv_anti₀ (hlow.trans_le hx.1) hx.2
  have lo : x⁻¹ ≤ a.lower⁻¹ := inv_anti₀ hlow hx.1
  unfold recipPos
  simp only [valid_of_contains hx,decide_eq_true hlo,Bool.and_self,if_true]
  constructor
  · refine le_trans ?_ up
    change ((↑(unit^2 / a.hi) : ℝ)/(unit:ℝ)) ≤ ((a.hi:ℝ)/unit)⁻¹
    apply (div_le_iff₀ unit_pos).mpr
    calc _ ≤ ((unit^2:ℤ):ℝ)/(a.hi:ℝ) := ediv_real_le (unit^2) _ hi
         _ = _ := by push_cast; field_simp [hr.ne',unit_pos.ne']
  · refine lo.trans ?_
    change ((a.lo:ℝ)/unit)⁻¹ ≤ (↑(ceilDiv (unit^2) a.lo):ℝ)/unit
    apply (le_div_iff₀ unit_pos).mpr
    calc _ = ((unit^2:ℤ):ℝ)/(a.lo:ℝ) := by push_cast; field_simp [hl.ne',unit_pos.ne']
         _ ≤ _ := real_le_ceilDiv (unit^2) _ hlo

theorem contains_divPos {a b : I} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y)
    (hb : 0 < b.lo) : (divPos a b).Contains (x/y) := by
  simpa only [divPos,div_eq_mul_inv] using contains_mul hx (contains_recipPos hy hb)

/-- The verifier compares the two squared integers to the endpoints.
Those two comparisons themselves suffice for the real square root. -/
theorem contains_sqrtI {a : I} {x : ℝ} (ha : a.Contains x)
    (good : ok (sqrtI a) = true) : (sqrtI a).Contains (Real.sqrt x) := by
  let l : ℤ := floorSqrt (a.lo * unit).toNat
  let u : ℤ := (floorSqrt (a.hi * unit).toNat:ℤ)+1
  have form : sqrtI a = (if ok a = true ∧ 0 ≤ a.lo then
      if l^2 ≤ a.lo*unit ∧ a.hi*unit ≤ u^2 then ⟨l,u⟩ else invalid else invalid) := by
    simp [sqrtI,l,u]
  rw [form] at good ⊢
  by_cases h : ok a = true ∧ 0 ≤ a.lo
  case neg => simp only [if_neg h] at good; contradiction
  simp only [if_pos h] at good ⊢
  by_cases h' : l^2 ≤ a.lo*unit ∧ a.hi*unit ≤ u^2
  case neg => simp only [if_neg h'] at good; contradiction
  rw [if_pos h']
  have up : 0 ≤ (u:ℝ) := by dsimp [u]; positivity
  have hl : (l:ℝ)^2 ≤ (a.lo:ℝ)*(unit:ℝ) := by exact_mod_cast h'.1
  have hu : (a.hi:ℝ)*(unit:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast h'.2
  have hx : 0 ≤ x := (div_nonneg (by exact_mod_cast h.2) unit_pos.le).trans ha.1
  have sqr := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg x
  have lo := (div_le_iff₀ unit_pos).mp ha.1
  have hi := (le_div_iff₀ unit_pos).mp ha.2
  constructor
  · change (l:ℝ)/(unit:ℝ) ≤ Real.sqrt x
    apply (div_le_iff₀ unit_pos).mpr
    have hsq : (l:ℝ)^2 ≤ (Real.sqrt x*(unit:ℝ))^2 := by
      rw [mul_pow,sqr]; exact hl.trans (by nlinarith only [mul_le_mul_of_nonneg_right lo unit_pos.le])
    exact le_of_sq_le_sq hsq (mul_nonneg hn unit_pos.le)
  · change Real.sqrt x ≤ (u:ℝ)/(unit:ℝ)
    apply (le_div_iff₀ unit_pos).mpr
    have hsq : (Real.sqrt x*(unit:ℝ))^2 ≤ (u:ℝ)^2 := by
      rw [mul_pow,sqr]; exact (by nlinarith only [mul_le_mul_of_nonneg_right hi unit_pos.le] : x*(unit:ℝ)^2 ≤ (a.hi:ℝ)*unit).trans hu
    exact le_of_sq_le_sq hsq up

end SPA.I

namespace SPA.I

private abbrev PowState := MProd ℕ (MProd I I)

private def powStep (_ : ℕ) (s : PowState) : ForInStep PowState :=
  if s.1 % 2 = 1 then
    .yield ⟨s.1/2, mul s.2.1 s.2.1, mul s.2.2 s.2.1⟩
  else
    .yield ⟨s.1/2, mul s.2.1 s.2.1, s.2.2⟩

private def yOf : PowState → I | ⟨_,_,y⟩ => y

private theorem powList_correct (ks : List ℕ) (n : ℕ) (x y : I) (a b : ℝ)
    (hx : x.Contains a) (hy : y.Contains b) (hn : n < 2^ks.length) :
    (yOf (forIn (m := Id) ks (⟨n,x,y⟩ : PowState) powStep)).Contains (b*a^n) := by
  induction ks generalizing n x y a b with
  | nil =>
    have z : n=0 := by simpa using hn
    subst n
    simpa [yOf] using! hy
  | cons k ks ih =>
    rw [List.forIn_cons]
    have half : n/2 < 2^ks.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr <| by
      simpa [List.length_cons,pow_succ] using hn
    by_cases odd : n%2=1
    · simp only [powStep,odd,if_true]
      have q := ih (n/2) (mul x x) (mul y x) (a*a) (b*a) (contains_mul hx hx) (contains_mul hy hx) half
      convert! q using 1
      rw [←sq,←pow_mul]
      have h : n = 2*(n/2)+1 := by omega
      calc b*a^n = b*(a^(2*(n/2))*a) := by conv_lhs => rw [h,pow_succ]
           _ = _ := by ring
    · simp only [powStep,odd,if_false]
      have q := ih (n/2) (mul x x) y (a*a) b (contains_mul hx hx) hy half
      convert! q using 1
      rw [←sq,←pow_mul]
      have h : 2*(n/2)=n := by omega
      rw [h]

/-- Soundness of the binary exponentiation actually used to compute
powers of moment enclosures. Its loop invariant tracks the remaining
exponent and its exact real contribution to the running product. -/
theorem contains_powI {x : I} {a : ℝ} (h : x.Contains a) (n : ℕ) :
    (powI x n).Contains (a^n) := by
  have repr : powI x n = yOf (forIn (m := Id) [:n.log2+1] (⟨n,x,one⟩ : PowState) powStep) := rfl
  rw [repr,Std.Legacy.Range.forIn_eq_forIn_range']
  have eno : one.Contains (1:ℝ) := by simpa [one] using contains_whole 1
  have goal := powList_correct (List.range' 0 (n.log2+1) 1) n x one a 1 h eno
    (by simpa only [List.length_range'] using (Nat.lt_log2_self (n := n)))
  simpa [Std.Legacy.Range.size] using goal

end SPA.I

namespace SPA.I

theorem contains_absI {x : ℝ} {a : I} (ha : a.Contains x) : (absI a).Contains |x| := by
  have hv := valid_of_contains ha
  simp only [absI,hv,Bool.not_true,Bool.false_eq_true,if_false]
  by_cases hl : 0 ≤ a.lo
  · rw [if_pos hl,abs_of_nonneg]
    · exact ha
    · exact (div_nonneg (by exact_mod_cast hl) unit_pos.le).trans ha.1
  rw [if_neg hl]
  by_cases hh : a.hi ≤ 0
  · rw [if_pos hh,abs_of_nonpos]
    · exact contains_neg ha
    · exact ha.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) unit_pos.le)
  rw [if_neg hh]
  constructor
  · simp [lower]
  · apply abs_le.mpr
    change -((↑(max (-a.lo) a.hi):ℝ)/unit) ≤ x ∧ x ≤ ((↑(max (-a.lo) a.hi):ℝ)/unit)
    have h₁ : -(a.lo:ℝ) ≤ ((max (-a.lo) a.hi:ℤ):ℝ) := by exact_mod_cast le_max_left (-a.lo) a.hi
    have h₂ : (a.hi:ℝ) ≤ ((max (-a.lo) a.hi:ℤ):ℝ) := by exact_mod_cast le_max_right (-a.lo) a.hi
    exact ⟨(by simpa [neg_div] using! neg_le_neg (div_le_div_of_nonneg_right h₁ unit_pos.le) : _ ≤ a.lower).trans ha.1,
      ha.2.trans (div_le_div_of_nonneg_right h₂ unit_pos.le)⟩

end SPA.I
namespace SPA.Global
open SurveyPropagation.Fourier ThreeBox

private def coeff64 (n j h : ℕ) (a : PairI) : PairI :=
  let b := (mesh*h : Int) - (mesh/2)*n
  let den := mesh*(h+1)
  ⟨overNat (add (signedScale a.re b) (scale a.im j)) den,
   overNat (sub (signedScale a.im b) (scale a.re j)) den⟩

private theorem coeff64_step (n j h : ℕ) (a : PairI) (v : ℂ) (hv : a.Contains v) :
    (coeff64 n j h a).Contains ((((h:ℂ)-node n ((j:ℝ)/64))*v)/((h:ℂ)+1)) := by
  let m : ℤ := 64*(h:ℤ)-32*(n:ℤ)
  have hr := I.contains_overNat (I.contains_add (signedScale_correct hv.1 m) (I.contains_scale hv.2 j))
    (show 0 < 64*(h+1) by omega)
  have hi := I.contains_overNat (I.contains_sub (signedScale_correct hv.2 m) (I.contains_scale hv.1 j))
    (show 0 < 64*(h+1) by omega)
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

end SPA.Global

namespace SPA.Global
open SurveyPropagation.Fourier ThreeBox
private abbrev CState := MProd PairI (Array Int)
private def extendC (n j h : ℕ) (s : CState) : CState :=
  let a := coeff64 n j h s.1
  ⟨a,s.2.push a.re.hi⟩

private def stepC (n j h : ℕ) (s : CState) : Option (ForInStep CState) := do
  let a := coeff64 n j h s.1
  guard (ok a.re && ok a.im)
  return .yield (extendC n j h s)

private def EnclosesC (n j h : ℕ) (s : CState) : Prop :=
  s.1.Contains (coefficient (node n ((j:ℝ)/64)) h) ∧ s.2.size = h ∧
    ∀ i < h, (coefficient (node n ((j:ℝ)/64)) (i+1)).re ≤ ((s.2[i]!:ℤ):ℝ)/unit

private theorem extendC_correct {n j h : ℕ} {s : CState} (hs : EnclosesC n j h s) :
    stepC n j h s = some (.yield (extendC n j h s)) ∧ EnclosesC n j (h+1) (extendC n j h s) := by
  rcases hs with ⟨hold,size,values⟩
  let a := coeff64 n j h s.1
  have hd : a.Contains (coefficient (node n ((j:ℝ)/64)) (h+1)) :=
    coeff64_step n j h _ _ hold
  have hv := I.valid_of_contains hd.1
  have hv' := I.valid_of_contains hd.2
  constructor
  · simp [stepC,← show a = coeff64 n j h s.1 from rfl,hv,hv']
  refine ⟨hd,by simp [extendC,size],?_⟩
  intro i hi
  change _ ≤ ((s.2.push a.re.hi)[i]! : ℝ)/unit
  have hs' : i < (s.2.push a.re.hi).size := by simpa [size] using hi
  rw [getElem!_pos (s.2.push a.re.hi) i hs']
  by_cases hj : i < h
  · have hlt : i < s.2.size := size.symm ▸ hj
    rw [Array.getElem_push_lt hlt,←getElem!_pos s.2 i hlt]
    exact values _ hj
  · have he : i = s.2.size := by omega
    subst i
    rw [Array.getElem_push_eq,size]
    exact hd.1.2

private theorem coeff_loop (n j h L : ℕ) (s : CState) (hs : EnclosesC n j h s) :
    ∃ t, forIn (m := Option) (List.range' h L 1) s (stepC n j) = some t ∧ EnclosesC n j (h+L) t := by
  induction L generalizing h s with
  | zero => exact ⟨s,rfl,hs⟩
  | succ L ih =>
    obtain ⟨eq,good⟩ := extendC_correct hs
    obtain ⟨t,run,good'⟩ := ih (h+1) _ good
    refine ⟨t,?_,by convert! good' using 1; omega⟩
    rw [List.range'_succ,List.forIn_cons,eq]
    exact run

/-- The real coefficients and the terminal complex norm stored in the
actual 64-mesh coefficient table enclose the binomial coefficients at
the exact frequency, simultaneously for all 256 indices. -/
theorem coefficientNode_correct {n j : ℕ} {c : CoeffNode} (hc : coefficientNode n j = some c) :
    c.reUpper.size = headSize ∧
    (∀ i < headSize, (coefficient (node n ((j:ℝ)/64)) (i+1)).re ≤ (c.reUpper[i]!:ℝ)/unit) ∧
    ‖coefficient (node n ((j:ℝ)/64)) headSize‖ ≤ (c.tailMod:ℝ)/unit := by
  let init : CState := ⟨⟨one,zero⟩,Array.mkEmpty headSize⟩
  have h0 : EnclosesC n j 0 init := by
    refine ⟨⟨?_,?_⟩,rfl,fun _ hi => False.elim (by omega)⟩
    · simpa [init,coefficient,one] using I.contains_whole 1
    · simpa [init,coefficient,zero] using I.contains_whole 0
  obtain ⟨s,run,good⟩ := coeff_loop n j 0 headSize init h0
  have inRange : forIn (m := Option) [:headSize] init (stepC n j) = some s := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa [Std.Legacy.Range.size] using run
  let amp (a : PairI) : I := sqrtI (add (powI (absI a.re) 2) (powI (absI a.im) 2))
  let last (s : CState) : Option CoeffNode := do
    let norm := amp s.1
    guard (ok norm)
    return ⟨s.2,norm.hi⟩
  have repr : coefficientNode n j = (forIn (m := Option) [:headSize] init (stepC n j) >>= last) := by
    rfl
  rw [repr,inRange] at hc
  change last s = some c at hc
  by_cases hv : ok (amp s.1) = true
  · simp [last,hv] at hc
    subst c
    rcases good with ⟨hc',size,values⟩
    simp only [zero_add] at hc' size values
    refine ⟨size,values,?_⟩
    have hr := I.contains_powI (I.contains_absI hc'.1) 2
    have hi := I.contains_powI (I.contains_absI hc'.2) 2
    have hm := I.contains_sqrtI (I.contains_add hr hi) hv
    simpa only [sq_abs,←Complex.norm_eq_sqrt_sq_add_sq] using! hm.2
  · simp [last,hv] at hc
end SPA.Global
namespace SPA.Global
open scoped BigOperators
noncomputable section

private def termInt (caps : SpectralInput) (c : CoeffNode) (i : ℕ) : ℤ :=
  let a := c.reUpper[i]!
  a * (if 0 ≤ a then caps.upper[i]! else caps.lower[i]!)

private theorem for_sum (f : ℕ → ℤ) (is : List ℕ) (s : ℤ) :
    forIn (m := Id) is s (fun i z => pure (.yield (z+f i))) = s + (is.map f).sum := by
  induction is generalizing s with
  | nil => simp; rfl
  | cons i is ih =>
    rw [List.forIn_cons]
    change forIn (m := Id) is (s+f i) _ = _
    rw [ih]
    simp [add_assoc]

private theorem raw_node_eq (caps : SpectralInput) (c : CoeffNode) :
    (nodeUpper caps c).hi = ceilDiv (c.tailMod*caps.tail +
       ∑ i ∈ Finset.range c.reUpper.size, termInt caps c i) unit := by
  change ceilDiv (forIn (m := Id) [:c.reUpper.size] (c.tailMod*caps.tail)
    (fun i z => pure (.yield (z+termInt caps c i)))) unit = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range',for_sum]
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one,
    ← List.range_eq_range']
  have h := List.sum_toFinset (termInt caps c) (List.nodup_range (n := c.reUpper.size))
  have eqq : (List.range c.reUpper.size).toFinset = Finset.range c.reUpper.size := by ext; simp
  rw [eqq] at h
  exact congrArg (fun z : ℤ => ceilDiv (c.tailMod*caps.tail+z) unit) h.symm

/-- The verifier rounds the signed coefficients upwards before selecting
a moment endpoint by sign. This bounds the exact transform also when
a coefficient interval straddles zero. -/
theorem nodeUpper_sound (caps : SpectralInput) (c : CoeffNode)
    (coef moment : ℕ → ℝ) (tail : ℝ)
    (ht : tail ≤ (c.tailMod : ℝ)*(caps.tail:ℝ)/(unit:ℝ)^2)
    (hc : ∀ i < c.reUpper.size, coef i ≤ (c.reUpper[i]!:ℝ)/unit)
    (hn : ∀ i < c.reUpper.size, 0 ≤ moment i)
    (hm : ∀ i < c.reUpper.size,
      (caps.lower[i]!:ℝ)/unit ≤ moment i ∧ moment i ≤ (caps.upper[i]!:ℝ)/unit) :
    tail + ∑ i ∈ Finset.range c.reUpper.size, coef i*moment i ≤ (nodeUpper caps c).upper := by
  have hp := I.unit_pos
  have hZ : (0:ℤ)<unit := by exact_mod_cast hp
  have term_le (i : ℕ) (hi : i ∈ Finset.range c.reUpper.size) :
      coef i * moment i ≤ ((termInt caps c i:ℤ):ℝ)/(unit:ℝ)^2 := by
    have h := Finset.mem_range.mp hi
    have hle := mul_le_mul_of_nonneg_right (hc i h) (hn i h)
    apply hle.trans
    unfold termInt
    by_cases hz : 0 ≤ c.reUpper[i]!
    · simp only [if_pos hz,Int.cast_mul]
      have hq : 0 ≤ (c.reUpper[i]!:ℝ)/(unit:ℝ) := div_nonneg (by exact_mod_cast hz) hp.le
      calc _ ≤ ((c.reUpper[i]!:ℝ)/unit)*((caps.upper[i]!:ℝ)/unit) :=
            mul_le_mul_of_nonneg_left (hm i h).2 hq
           _ = _ := by ring
    · simp only [if_neg hz,Int.cast_mul]
      have hq : (c.reUpper[i]!:ℝ)/(unit:ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt (lt_of_not_ge hz)) hp.le
      calc _ ≤ ((c.reUpper[i]!:ℝ)/unit)*((caps.lower[i]!:ℝ)/unit) :=
            mul_le_mul_of_nonpos_left (hm i h).1 hq
           _ = _ := by ring
  let z := c.tailMod*caps.tail + ∑ i ∈ Finset.range c.reUpper.size, termInt caps c i
  calc
    _ ≤ (c.tailMod:ℝ)*(caps.tail:ℝ)/(unit:ℝ)^2 +
        ∑ i ∈ Finset.range c.reUpper.size, ((termInt caps c i:ℤ):ℝ)/(unit:ℝ)^2 :=
        add_le_add ht (Finset.sum_le_sum term_le)
    _ = (z:ℝ)/(unit:ℝ)^2 := by push_cast [z]; rw [add_div,Finset.sum_div]
    _ ≤ (ceilDiv z unit:ℝ)/(unit:ℝ) := by
      have hz := I.real_le_ceilDiv z unit hZ
      convert! div_le_div_of_nonneg_right hz hp.le using 1
      ring
    _ = _ := by rw [I.upper,raw_node_eq]

end
end SPA.Global

namespace SurveyPropagation.Fourier
open SPA SPA.Global MeasureTheory
open scoped BigOperators

/-- Global Gram nodes are upper bounds for the centered real transform of
the actual product warning law. Only nonnegative moment enclosures and
a tail sum for those moments are required of the spectral input. -/
theorem true_transform_node (m n j : ℕ) (hm : 0 < m) (x : Law) (hi : finiteInverse x)
    (caps : SpectralInput) (c : CoeffNode) (hc : coefficientNode n j = some c)
    (hb : ((n:ℝ)/2)^2+((j:ℝ)/64)^2 ≤ 2*headSize*((n:ℝ)/2+1)+1)
    (head : ∀ i < headSize, (caps.lower[i]!:ℝ)/unit ≤ (moment x (i+1))^m ∧
       (moment x (i+1))^m ≤ (caps.upper[i]!:ℝ)/unit)
    (tail : ∑' j, (moment x (j+(headSize+1)))^m ≤ (caps.tail:ℝ)/unit) :
    (∫ r, mark (node n ((j:ℝ)/64)) r ∂(productLaw m hm x : Measure Message)).re-1 ≤
      (nodeUpper caps c).upper := by
  let z := node n ((j:ℝ)/64)
  let w := productLaw m hm x
  let a (h : ℕ) : ℂ := coefficient z h * ((moment x h)^m:ℝ)
  have hw := finiteInverse_productLaw m hm x hi
  have hs : HasSum a (∫ r, mark z r ∂(w : Measure Message)) := by
    simpa only [a,w,productLaw_moment] using expected_binomial w hw hb
  have htr := (hasSum_nat_add_iff' (headSize+1)).mpr hs
  have pos (h : ℕ) : 0 ≤ (moment x h)^m := pow_nonneg (integral_nonneg (fun r => pow_nonneg r.2.1 h)) _
  have summable : Summable (fun i => (moment x (i+(headSize+1)))^m) := by
    simpa only [w,productLaw_moment] using (summable_nat_add_iff (headSize+1)).mpr (hasSum_moments w hw).summable
  have est (i : ℕ) : ‖a (i+(headSize+1))‖ ≤ ‖coefficient z headSize‖*(moment x (i+(headSize+1)))^m := by
    simp only [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos _)]
    exact mul_le_mul_of_nonneg_right (coefficient_tail (by omega) hb) (pos _)
  have hsum : ‖(∫ r, mark z r ∂(w : Measure Message)) - ∑ i ∈ Finset.range (headSize+1), a i‖ ≤
      ‖coefficient z headSize‖*∑' i, (moment x (i+(headSize+1)))^m := by
    rw [←htr.tsum_eq,←tsum_mul_left]
    exact (norm_tsum_le_tsum_norm htr.summable.norm).trans
      (htr.summable.norm.tsum_le_tsum est (summable.mul_left _))
  have h := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hsum)
  simp only [a,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at h
  rw [Finset.sum_range_succ'] at h
  have mo : moment x 0 = 1 := by simp [moment]
  have co : coefficient z 0 = 1 := rfl
  simp only [mo,co,one_pow,Complex.one_re,one_mul] at h
  obtain ⟨sz,ac,tmod⟩ := coefficientNode_correct hc
  have tailpos : 0 ≤ ∑' i, (moment x (i+(headSize+1)))^m := tsum_nonneg (fun i : ℕ => pos (i+(headSize+1)))
  have ht : ‖coefficient z headSize‖*(∑' i, (moment x (i+(headSize+1)))^m) ≤
      (c.tailMod:ℝ)*(caps.tail:ℝ)/(unit:ℝ)^2 := by
    calc _ ≤ ((c.tailMod:ℝ)/unit)*((caps.tail:ℝ)/unit) :=
            mul_le_mul tmod tail tailpos ((norm_nonneg _).trans tmod)
         _ = _ := by ring
  have p := nodeUpper_sound caps c (fun i => (coefficient z (i+1)).re)
    (fun i => (moment x (i+1))^m) _ ht (sz.symm ▸ ac) (fun i _ => pos _) (sz.symm ▸ head)
  rw [sz] at p
  linarith only [h,p]

end SurveyPropagation.Fourier

namespace SPA.Global
open ThreeBox SurveyPropagation SurveyPropagation.Fourier

private def harm (h : ℕ) : ℝ := ∑ i ∈ Finset.range h, 1 / ((i:ℝ)+1)
private def sqTerm (m : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  2*harm i * (u i)^m / ((i:ℝ)+1)
private def ArrayRealBounds (v : Array Int) (h : ℕ) (μ : ℕ → ℝ) (lower : Bool) : Prop :=
  v.size = h ∧ ∀ i < h, if lower then (v[i]!:ℝ)/unit ≤ μ i else μ i ≤ (v[i]!:ℝ)/unit

private theorem push_bounds {v : Array Int} {h : ℕ} {μ : ℕ → ℝ} {lower : Bool}
    {z : ℤ} (ha : ArrayRealBounds v h μ lower)
    (hz : if lower then (z:ℝ)/unit ≤ μ h else μ h ≤ (z:ℝ)/unit) :
    ArrayRealBounds (v.push z) (h+1) μ lower := by
  obtain ⟨sz,old⟩ := ha
  refine ⟨by simp [sz],?_⟩
  intro i hi
  have hnext : i < (v.push z).size := by simpa [sz] using hi
  rw [getElem!_pos (v.push z) i hnext]
  by_cases was : i < h
  · have index : i < v.size := by omega
    rw [Array.getElem_push_lt index,←getElem!_pos v i index]
    exact old i was
  · have eq : i=v.size := by omega
    subst i
    rw [Array.getElem_push_eq,sz]
    exact hz

private abbrev SiState := MProd I (MProd I (MProd (Array Int) (Array Int)))
private def los (k h : ℕ) (b : MomentBounds) := powI b.lower[h-1]! (k-1)
private def his (k h : ℕ) (b : MomentBounds) := powI b.upper[h-1]! (k-1)
private def siGuard (k n : ℕ) (b : MomentBounds) : Bool :=
  let l := los k n b
  let u := his k n b
  ok l && ok u && 0 ≤ l.lo && l.lo ≤ u.hi
private def advanceSi (k h : ℕ) (b : MomentBounds) (s : SiState) : SiState :=
  let l := los k h b
  let u := his k h b
  ⟨add s.1 (overNat (scale (mul s.2.1 u) 2) h),
   add s.2.1 (rat 1 h), s.2.2.1.push u.hi, s.2.2.2.push l.lo⟩
private def siStep (k : ℕ) (b : MomentBounds) (h : ℕ) (s : SiState) : Option (ForInStep SiState) := do
  guard (siGuard k h b)
  return .yield (advanceSi k h b s)

private def SiValid (b : MomentBounds) (k h : ℕ) (u μ : ℕ → ℝ) (s : SiState) : Prop :=
  s.1.Contains (b.tail.upper + ∑ i ∈ Finset.range h, sqTerm (k-1) u i) ∧
  s.2.1.Contains (harm h) ∧ ArrayRealBounds s.2.2.1 h μ false ∧ ArrayRealBounds s.2.2.2 h μ true

private theorem advanceSi_correct (k h : ℕ) (b : MomentBounds) (s : SiState)
    (l u p : ℕ → ℝ) (hs : SiValid b k h u (fun i => (p i)^(k-1)) s)
    (lb : b.lower[h]!.Contains (l h)) (ub : b.upper[h]!.Contains (u h))
    (hl : 0 ≤ l h) (hlp : l h ≤ p h) (hpu : p h ≤ u h) :
    SiValid b k (h+1) u (fun i => (p i)^(k-1)) (advanceSi k (h+1) b s) := by
  rcases hs with ⟨sq,hr,hh,lh⟩
  have a : (los k (h+1) b).Contains ((l h)^(k-1)) := I.contains_powI lb _
  have z : (his k (h+1) b).Contains ((u h)^(k-1)) := I.contains_powI ub _
  have x := I.contains_add sq (I.contains_overNat (I.contains_scale (I.contains_mul hr z) 2)
      (show 0 < h+1 by omega))
  have t := I.contains_add hr (I.contains_rat 1 (h+1) (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · change (add s.1 _).Contains _
    rw [Finset.sum_range_succ,←add_assoc]
    convert! x using 1
    unfold sqTerm; push_cast; ring
  · change (add s.2.1 _).Contains _
    simpa [harm,Finset.sum_range_succ] using t
  · apply push_bounds hh
    change (p h)^(k-1) ≤ _
    exact (pow_le_pow_left₀ (hl.trans hlp) hpu _).trans z.2
  · apply push_bounds lh
    change _ ≤ (p h)^(k-1)
    exact a.1.trans (pow_le_pow_left₀ hl hlp _)

private theorem siLoop (k h L : ℕ) (b : MomentBounds) (s r : SiState)
    (l u p : ℕ → ℝ) (hs : SiValid b k h u (fun i => (p i)^(k-1)) s)
    (hd : ∀ i, h ≤ i → i < h+L → b.lower[i]!.Contains (l i) ∧
      b.upper[i]!.Contains (u i) ∧ 0 ≤ l i ∧ l i ≤ p i ∧ p i ≤ u i)
    (run : forIn (m := Option) (List.range' (h+1) L 1) s (siStep k b) = some r) :
    SiValid b k (h+L) u (fun i => (p i)^(k-1)) r := by
  induction L generalizing h s with
  | zero =>
    change some s = some r at run
    have e := Option.some.inj run
    subst s
    exact hs
  | succ L ih =>
    rw [List.range'_succ,List.forIn_cons] at run
    by_cases good : siGuard k (h+1) b = true
    · simp [siStep,good] at run
      obtain ⟨lb,ub,hl,lp,pu⟩ := hd h (by omega) (by omega)
      have hh := advanceSi_correct k h b s l u p hs lb ub hl lp pu
      have result := ih (h+1) _ hh (fun i left right => hd i (by omega) (by omega)) run
      convert! result using 1; omega
    · simp [siStep,good] at run

end SPA.Global

namespace SPA.Global
open ThreeBox SurveyPropagation SurveyPropagation.Fourier

private theorem sq_integral_le (k : ℕ) (hk : 0 < k-1) (x : SurveyPropagation.Law) (hi : finiteInverse x)
    (b : MomentBounds) (u : ℕ → ℝ)
    (head : ∀ i < headSize, SurveyPropagation.moment x (i+1) ≤ u i)
    (tail : ∑' i, (SurveyPropagation.moment x (i+(headSize+1)))^(k-1) ≤ b.tail.upper) :
    (∫ p, (SurveyPropagation.logCost p)^2 ∂(productLaw (k-1) hk x : Measure Message)) ≤
       b.tail.upper + ∑ i ∈ Finset.range headSize, sqTerm (k-1) u i := by
  have base := logCost_warning_sq_cutoff x hi (k-1) 255 hk
  have idH : headSize = 255+1 := rfl
  have tail' : ∑' i, (SurveyPropagation.moment x (i+255+2))^(k-1) ≤ b.tail.upper := by
    simpa only [idH,Nat.add_assoc] using tail
  have terms (i : ℕ) (mem : i ∈ Finset.range 255) :
      logSquareCoeff i * (SurveyPropagation.moment x (i+2))^(k-1) ≤ sqTerm (k-1) u (i+1) := by
    have index : i+1 < headSize := by rw [idH]; exact Nat.succ_lt_succ (Finset.mem_range.mp mem)
    have hpow := pow_le_pow_left₀ (show 0 ≤ SurveyPropagation.moment x (i+2) from integral_nonneg (fun r => pow_nonneg r.2.1 _)) (head (i+1) index) (k-1)
    have c : 0 ≤ logSquareCoeff i := by unfold logSquareCoeff; positivity
    have t := mul_le_mul_of_nonneg_left hpow c
    convert! t using 1
    unfold sqTerm logSquareCoeff harm; push_cast; ring
  have full := add_le_add (Finset.sum_le_sum terms) tail'
  rw [idH, Finset.sum_range_succ']
  simpa only [sqTerm,harm,Finset.range_zero,Finset.sum_empty,mul_zero,zero_mul,zero_div,add_zero,
    add_comm b.tail.upper _] using base.trans full

/-- The actual 256-step input construction passes from a moment box to
enclosures for the product warning moments, its ordinary moment tail,
and the second log moment used in the 1/64 frequency interpolation. -/
theorem spectralInput_correct {k : ℕ} (hk : 0 < k-1) (b : MomentBounds)
    (caps : SpectralInput) (success : spectralInput k b = some caps)
    (x : SurveyPropagation.Law) (hi : finiteInverse x) (l u : ℕ → ℝ)
    (head : ∀ i < headSize, b.lower[i]!.Contains (l i) ∧
        b.upper[i]!.Contains (u i) ∧ 0 ≤ l i ∧ l i ≤ SurveyPropagation.moment x (i+1) ∧ SurveyPropagation.moment x (i+1) ≤ u i)
    (tail : ∑' i, (SurveyPropagation.moment x (i+(headSize+1)))^(k-1) ≤ b.tail.upper) :
    (∀ i < headSize, (caps.lower[i]!:ℝ)/unit ≤ (SurveyPropagation.moment x (i+1))^(k-1) ∧
        (SurveyPropagation.moment x (i+1))^(k-1) ≤ (caps.upper[i]!:ℝ)/unit) ∧
    (∑' i, (SurveyPropagation.moment x (i+(headSize+1)))^(k-1) ≤ (caps.tail:ℝ)/unit) ∧
    (∫ p, (SurveyPropagation.logCost p)^2 ∂(productLaw (k-1) hk x : Measure Message))/(8*64^2) ≤ caps.meshError.lower := by
  let init : SiState := ⟨b.tail,zero,#[],#[]⟩
  let finish (s : SiState) : Option SpectralInput := do
    guard (ok s.1)
    return ⟨s.2.2.1,s.2.2.2,b.tail.hi,upperPt (overNat s.1 (8*mesh^2))⟩
  let valid := b.lower.size=headSize && b.upper.size=headSize && ok b.tail && 0 ≤ b.tail.lo
  have repr : spectralInput k b = (do
      guard (valid = true)
      let s ← forIn (m := Option) [1:headSize+1] init (siStep k b)
      finish s) := rfl
  rw [repr] at success
  by_cases initial : valid = true
  · simp [initial] at success
    cases rr : forIn (m := Option) (List.range' 1 headSize 1) init (siStep k b) with
    | none => simp [rr] at success
    | some s =>
      rw [rr] at success
      change finish s = some caps at success
      by_cases okay : ok s.1 = true
      case neg => simp [finish,okay] at success
      simp [finish,okay] at success
      subst caps
      have initvalid : ok b.tail = true := by
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at initial
        exact initial.1.2
      have tailsound : b.tail.Contains b.tail.upper := by
        refine ⟨(div_le_div_iff_of_pos_right I.unit_pos).mpr ?_,le_rfl⟩
        exact_mod_cast (of_decide_eq_true initvalid : b.tail.lo ≤ b.tail.hi)
      have s0 : SiValid b k 0 u (fun i => (SurveyPropagation.moment x (i+1))^(k-1)) init := by
        refine ⟨by simpa [init] using tailsound,?_,⟨rfl,by simp⟩,⟨rfl,by simp⟩⟩
        simpa [init,harm,zero] using I.contains_whole 0
      have fl : forIn (m := Option) (List.range' (0+1) headSize 1) init (siStep k b) = some s := by
        exact rr
      obtain ⟨sq,_,upr,lwr⟩ := siLoop k 0 headSize b init s l u (fun i => SurveyPropagation.moment x (i+1)) s0
        (fun i _ hh => head i (by simpa using hh)) fl
      simp only [zero_add] at sq upr lwr
      refine ⟨fun i hh => ⟨lwr.2 i hh,upr.2 i hh⟩,tail,?_⟩
      have e := sq_integral_le k hk x hi b u (fun i hi => (head i hi).2.2.2.2) tail
      have q := I.contains_overNat sq (show 0 < 8*mesh^2 by decide)
      have v := I.valid_of_contains q
      simp only [upperPt,v,if_true,I.lower]
      apply le_trans ?_ q.2
      convert! div_le_div_of_nonneg_right e (show (0:ℝ) ≤ 8*64^2 by norm_num) using 1; norm_num [mesh]
  · simp [initial] at success

end SPA.Global
