module
public import ThreeSat.Curvature.Wave
import all ThreeSat.Curvature.Wave
public import ThreeSat.Hardy.Open
import all ThreeSat.Hardy.Open
@[expose] public section


/-! The Hardy estimate for a Mellin power. On the disc about 1
the argument of the base ranges over a half plane. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Phase

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric


def probe (w : ℂ) (x : ℝ) := (wave w x).re
def bound (w : ℂ) := (2:ℝ)^w.re * exp (π/2*|w.im|)
def readout (μ : Measure Msg) (w : ℂ) :=
  ∫ p : Msg, probe w (1-p.val) ∂μ

theorem inner_pos {z : ℂ} (h : z ∈ Hardy.inner) : 0 < z.re := by
  rw [Hardy.inner,mem_ball,dist_eq_norm] at h
  have hw := (abs_lt.mp ((Complex.abs_re_le_norm (z-1)).trans_lt h)).1
  simp only [Complex.sub_re,Complex.one_re] at hw
  linarith

theorem cpow_bound {w z : ℂ} (hw : 0 ≤ w.re) (h : z ∈ Hardy.inner) :
    ‖z^w‖ ≤ bound w := by
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr (inner_pos h).le
  have hz : z ≠ 0 := by intro he; simpa [he] using inner_pos h
  have hu : ‖z‖ ≤ 2 := by
    rw [Hardy.inner,mem_ball,dist_eq_norm] at h
    linarith only [norm_sub_norm_le z 1,norm_one (α:=ℂ),h]
  rw [Complex.norm_cpow_of_ne_zero hz,div_eq_mul_inv,← Real.exp_neg,bound]
  gcongr
  exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))

theorem open_test {w : ℂ} (hw : 0 ≤ w.re) : OpenTest (probe w) (bound w) := by
  let F (z : ℂ) := (z^w+z^(conj w))/2
  have hp (v : ℂ) : DifferentiableOn ℂ (fun z => z^v) Hardy.inner :=
    fun z hz => ((differentiableAt_fun_id (𝕜:=ℂ)).cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (inner_pos hz)))).differentiableWithinAt
  refine ⟨by unfold bound; positivity,F,((hp w).add (hp _)).div_const _,?_,?_⟩
  · intro z hz
    have hh := cpow_bound (w:=conj w) (by simpa using hw) hz
    rw [show bound (conj w) = bound w by simp [bound]] at hh
    unfold F
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [norm_add_le (z^w) (z^conj w),cpow_bound hw hz,hh]
  intro x hx
  have hh : (x:ℂ).arg ≠ π := by rw [Complex.arg_ofReal_of_nonneg hx.1.le]; exact Real.pi_ne_zero.symm
  unfold F
  rw [Complex.cpow_conj _ _ hh,Complex.conj_ofReal,Complex.add_conj,probe,wave]
  push_cast
  ring

theorem near {μ ν : Measure Msg} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e : ℝ} (h : Near μ ν e) (hμ : Hardy.Finite μ) (hν : Hardy.Finite ν) (he : 0 ≤ e)
    {w : ℂ} (hw : 0 ≤ w.re) :
    |readout μ w-readout ν w| ≤ e*bound w := by
  have hf := open_test hw
  have ht (ρ : Measure Msg) [IsProbabilityMeasure ρ] :
      Tendsto (fun n => ∫ p : Msg, (probe w ∘ radial n) (1-p.val) ∂ρ) atTop
        (𝓝 (readout ρ w)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => bound w)
      (fun n => ((hf.restrict n).meas.comp strengthGap_meas).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => hf.lim (strengthGap p).property)
    rw [Real.norm_eq_abs]
    exact (hf.restrict n).bound (Ioc_subset_Icc_self (strengthGap p).property)
  exact le_of_tendsto ((ht μ).sub (ht ν)).abs (Eventually.of_forall fun n =>
    h.jump hμ hν he (hf.restrict n))

end ThreeSat.Phase
