module
public import Gap.Column
import all Gap.Column
public import Gap.Matrix
import all Gap.Matrix
public import Gap.Residual
import all Gap.Residual
public import SurveyLink.Uninformative
import all SurveyLink.Uninformative
@[expose] public section


/-! A quantitative bound in the neighbourhood of the uninformative
experiment. The error allowance of the quadrature is paid before using
the strict margin of the finite matrix. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Gap

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Link

open ThreeSat.Curvature (design)
open ThreeSat.Blind ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Discount

variable {E : Experiment}

theorem strict (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hs : Curvature.shortfall E.warning ≤ 4/10000) :
    design.Strict (frame densities) E.warning (diag E).warning process.rate := by
  have hh : E.warning.prior = (diag E).warning.prior := by
    rw [diag_warning,diag_prior]
  have hw : Match E.warning (diag E).warning process.rate := Match.of_prior (h.power 1) ((diag_cal E).power 1) hh (safe_warning hp upper_rate)
  have he := phase_input hp
  intro y
  have h₁ := Batch.strict_certificate canonical (Batch.safe h he hp hs hw.left.rate) y
  have h₂ := Batch.measured_le h he hp hs hw.left.rate densities y
  have h₃ := Bands.lower canonical (by norm_num : (0:ℝ) < 20) Curvature.size.tau hw
    (h.power 1) ((diag_cal E).power 1) y retained retained
  linarith only [h₁,h₂,h₃,Bands.error_bound Curvature.size y]

theorem high (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hs : Curvature.shortfall E.warning ≤ 4/10000) :
    E.difference process.rate rSP ≤ -(8/10^6)*distance E^2 := by
  have hc := diagonal hp h hs
  have hr : 6 ≤ (process.rate:ℝ) :=
    le_trans (by norm_num : (6:ℝ) ≤ 63/10) rate_bounds.1.le
  rw [blind_tangent (frame densities) h hp rate_eq balanced]
  refine (Split.Design.strict_residual h (diag_cal _) (diag_prior E).symm
    (lt_of_lt_of_le (by norm_num) hr) hc (strict hp h hs)).trans ?_
  have h₁ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hr 2)
    (column hp h hc) (sq_nonneg _) (sq_nonneg _)
  have h₂ : distance E ^ 2 ≤ E.explained ^ 2 :=
    pow_le_pow_left₀ (distance_nonneg h) (min_le_left _ _) 2
  unfold vector at h₁
  linarith only [h₁,h₂,sq_nonneg E.explained]

end ThreeSat.Gap
