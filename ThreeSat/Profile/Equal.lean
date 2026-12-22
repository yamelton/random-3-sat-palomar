module
public import ThreeSat.Profile.Regular
import all ThreeSat.Profile.Regular
@[expose] public section


/-! The balanced background only depends on the product of the
two fields, through its positive square root. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Profile

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Polarized


def shared (s x : ℝ) (j : ℕ) :=
  x/(1+s*(1-x))*((1-s*x)/(1+s*(1-x)))^j

theorem shared_eq {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    normal s x x j = shared s x j := by
  have hn := norm_regular hs hx hx
  have he : Stability.norm (s*x) x = x*(1+s*(1-x)) := by unfold Stability.norm; ring
  have hu : 0 < 1+s*(1-x) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 (sub_nonneg.mpr hx.2))
  rw [normal,shared,root,norm_comm x (s*x),he]
  have := hx.1
  field_simp

def middle (s : ℝ) (z : ℂ) := 1+(s:ℂ)*(1-z)
variable {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 3/2)
include hs hz

theorem middle_re : 1/2 ≤ (middle s z).re := by
  simp [middle,Complex.mul_re]
  linarith only [mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hz) hs.1,hs.2]

theorem middle_top : ‖1-(s:ℂ)*z‖ ≤ ‖middle s z‖ := by
  let u := 1-(s:ℂ)*z
  have he : middle s z = u+s := by unfold middle u; ring
  have hw : 0 ≤ 2*u.re+s := by
    simp [u,Complex.mul_re]
    linarith only [mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hz) hs.1,hs.2]
  change ‖u‖ ≤ _
  rw [he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero]
  linarith only [mul_nonneg hs.1 hw]

omit hs hz

def rootC (z : ℂ) := z ^ ((↑(1/2:ℝ)):ℂ)

theorem rootC_le {z : ℂ} (hz : z ∈ Hardy.inner) : ‖rootC z‖ ≤ 3/2 := by
  rw [rootC,Complex.norm_cpow_real,← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num, (norm_disc (inside hz)).trans (by norm_num)⟩)

theorem rootC_diff : DifferentiableOn ℂ rootC Hardy.inner := by
  apply (differentiableOn_id).cpow_const
  intro z hz
  have hh := Complex.abs_re_le_norm (z-1)
  rw [Hardy.inner,mem_ball,dist_eq_norm] at hz
  rw [Complex.sub_re,Complex.one_re] at hh
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith only [(abs_le.mp hh).1,hz]))

include hs in
theorem shared_test (j : ℕ) :
    OpenTest (fun x => shared s (√x) j) 3 := by
  let d (z : ℂ) := middle s (rootC z)
  have hd : DifferentiableOn ℂ d Hardy.inner := by
    unfold d middle
    have := rootC_diff
    fun_prop
  have hv (z : ℂ) (hz : z ∈ Hardy.inner) : 1/2 ≤ ‖d z‖ :=
    (middle_re hs (rootC_le hz)).trans (Complex.re_le_norm _)
  have hn (z : ℂ) (hz : z ∈ Hardy.inner) : d z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hv _ hz))
  have hi : DifferentiableOn ℂ (fun z => 1-(s:ℂ)*rootC z) Hardy.inner := by
    have := rootC_diff
    fun_prop
  refine ⟨by norm_num,fun z => rootC z/d z * ((1-(s:ℂ)*rootC z)/d z)^j,
    (rootC_diff.div hd hn).mul ((hi.div hd hn).pow _),fun z hz => ?_,fun x hx => ?_⟩
  · exact col_bound (hn z hz) (by linarith only [hv _ hz,rootC_le hz])
      (middle_top hs (rootC_le hz)) j
  dsimp only [d,middle,rootC,shared,Real.sqrt_eq_rpow]
  simp only [Real.sqrt_eq_rpow,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_cpow hx.1.le]

theorem rescale {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) {f : ℝ → ℝ} {M : ℝ}
    (h : OpenTest f M) : OpenTest (fun x => f (b*x)) M := by
  obtain ⟨F,hd,hv,he⟩ := h.ext
  have hm : MapsTo (fun z : ℂ => (b:ℂ)*z) Hardy.inner Hardy.inner := by
    intro z hz
    rw [Hardy.inner,mem_ball,dist_eq_norm] at hz ⊢
    rw [show (b:ℂ)*z-1 = (b:ℂ)*(z-1)+((b:ℂ)-1) by ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hb.1,abs_of_nonpos (sub_nonpos.mpr hb.2),Complex.ofReal_one]
    linarith only [mul_lt_mul_of_pos_left hz hb.1]
  refine ⟨h.pos,F ∘ (fun z => (b:ℂ)*z),hd.comp (by fun_prop) hm,
    fun z hz => hv _ (hm hz),fun x hx => ?_⟩
  rw [Function.comp_apply,← Complex.ofReal_mul]
  exact he _ ⟨mul_pos hb.1 hx.1,mul_le_one₀ hb.2 hx.1.le hx.2⟩

end
end ThreeSat.Profile
