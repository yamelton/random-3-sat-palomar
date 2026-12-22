module
public import Mathlib
@[expose] public section


/-! A contour shift on a horizontal strip with quadratic decay.
The constants used for the vertical sides need not be effective. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

open Complex (I)

def strip (d : ℝ) := {z : ℂ | |z.im| ≤ d}
def line (u x : ℝ) : ℂ := x + u*I

theorem line_re (u x : ℝ) : (line u x).re = x := by simp [line]
theorem line_im (u x : ℝ) : (line u x).im = u := by simp [line]
@[simp] theorem line_zero (x : ℝ) : line 0 x = x := by simp [line]

structure Regular (d : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (strip d)
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip d, ‖f z‖*(1+z.re^2) ≤ C

variable {d u : ℝ} {f : ℂ → ℂ}

theorem line_mem (hu : |u| ≤ d) (x : ℝ) : line u x ∈ strip d := by
  simpa [strip,line_im] using hu

theorem Regular.cont (h : Regular d f) (hu : |u| ≤ d) :
    Continuous (fun x => f (line u x)) :=
  h.diff.continuousOn.comp_continuous (by unfold line; fun_prop) (line_mem hu)

theorem Regular.ints (h : Regular d f) (hu : |u| ≤ d) :
    Integrable (fun x => f (line u x)) := by
  obtain ⟨C,_,hb⟩ := h.decay
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (h.cont hu).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  simpa only [line_re] using hb _ (line_mem hu x)

theorem on_segment (hu : |u| ≤ d) {y : ℝ} (hy : y ∈ uIcc 0 u) : |y| ≤ d :=
  abs_le.mpr ((Set.uIcc_subset_Icc (a₁:=0) (b₁:=u)
    (show (0:ℝ) ∈ Icc (-d) d from ⟨neg_nonpos.mpr ((abs_nonneg _).trans hu),
      (abs_nonneg _).trans hu⟩) (abs_le.mp hu)) hy)

def side (f : ℂ → ℂ) (u x : ℝ) := I • (∫ y in (0:ℝ)..u, f (line y x))

theorem Regular.sides (h : Regular d f) (hu : |u| ≤ d) :
    Tendsto (side f u) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := h.decay
  have ht : Tendsto (fun x : ℝ => C/(1+x^2)*|u|) (cocompact ℝ) (𝓝 0) := by
    have hw : Tendsto (fun x : ℝ => x^2) (cocompact ℝ) atTop := by
      simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs] using
        (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_norm_cocompact_atTop (E:=ℝ))
    simpa using (tendsto_const_nhds (x:=C) |>.div_atTop
      (tendsto_atTop_mono (f:=fun x : ℝ => x^2) (fun x => le_add_of_nonneg_left (zero_le_one' ℝ)) hw)).mul_const |u|
  apply squeeze_zero_norm (fun x => ?_) ht
  rw [side,norm_smul,Complex.norm_I,one_mul]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=u) (C:=C/(1+x^2)) (f:=fun y => f (line y x))
    (fun y hy => (le_div_iff₀ (by positivity)).mpr (by
      simpa only [line_re] using hb _ (line_mem (on_segment hu (uIoc_subset_uIcc hy)) x)))

theorem Regular.shift (h : Regular d f) (hu : |u| ≤ d) :
    (∫ x : ℝ, f x) = ∫ x : ℝ, f (line u x) := by
  have hz : |(0:ℝ)| ≤ d := by rw [abs_zero]; exact (abs_nonneg _).trans hu
  have h₀ : Integrable (fun x : ℝ => f x) := by simpa using h.ints hz
  have ht := intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot
    (tendsto_id (α:=ℝ) (x:=atTop))
  have hs := intervalIntegral_tendsto_integral (h.ints hu) tendsto_neg_atTop_atBot tendsto_id
  have hw := ((ht.sub hs).add ((h.sides hu).mono_left (show (atTop : Filter ℝ) ≤ cocompact ℝ by
    rw [cocompact_eq_atBot_atTop]; exact le_sup_right))).sub
    (((h.sides hu).mono_left (show (atBot : Filter ℝ) ≤ cocompact ℝ by
      rw [cocompact_eq_atBot_atTop]; exact le_sup_left)).comp tendsto_neg_atTop_atBot)
  rw [add_zero,sub_zero] at hw
  refine sub_eq_zero.mp (tendsto_nhds_unique hw
    (tendsto_const_nhds.congr (fun x : ℝ => ?_)))
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-x,0⟩ ⟨x,u⟩
    (h.diff.mono fun z hz => on_segment hu hz.2)
  simpa [line,side] using he.symm

end ThreeSat.Mesh
