module
public import ThreeSat.Batch.Quadratic
import all ThreeSat.Batch.Quadratic
public import ThreeSat.Split.Criterion
import all ThreeSat.Split.Criterion
@[expose] public section


/-! Quantitative information comparison throughout the
uninformative region. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


open ThreeSat.Curvature (design)

variable {A : Densities} {E : Experiment} {P : Process}
    (h : E.Calibrated) (he : Phase.Input E.warning.prior P.rate)
    (hp : E.prior = P.data.ν) (hs : Curvature.shortfall E.warning ≤ 4/10000)
    (hr : 2*(P.rate:ℝ) ≤ 13)
include h he hp hs hr

omit h he hp hs hr in
theorem sum_all {f g : Sample → ℝ} (hh : ∀ (u : Sample), u.1 < G → u.2 ∈ block u.1 → f u ≤ g u) :
    ∑ u ∈ all, f u ≤ ∑ u ∈ all, g u := by
  rw [all,sum_sigma,sum_sigma]
  refine sum_le_sum fun i hi => sum_le_sum fun p hp => ?_
  exact hh ⟨i,p⟩ (mem_range.mp hi) (List.mem_toFinset.mp hp)

set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
theorem measured_le (A : Densities) (y : Split.Vector) :
    measured A y ≤ kept A 20 (Bands.part design E.warning (diag E).warning P.rate y)
      retained retained := by
  rw [measured,kept,samples]
  refine sum_all fun u hi ha => ?_
  rw [samples]
  refine sum_all fun v hj hb => ?_
  have hw := mul_le_mul_of_nonneg_left (price_ok h he hp hs hr hi hj ha hb)
    (mul_nonneg (s_nn _ (by norm_num : (0:ℝ)<20) A u.2) (t_nn 20 (by norm_num) A v.2))
  rw [mass,W,Bands.part]
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg
    (design.form y (rowS 20 u.2,rowT 20 v.2)))]

theorem passed (ha : Canonical A) :
    Bands.Passed design A E.warning (diag E).warning P.rate retained retained := by
  intro y
  have hh := certificate ha (safe h he hp hs hr) (input y)
  rw [quad_sum,base_matrix] at hh
  linarith only [hh,measured_le h he hp hs hr A y]

omit hr in
theorem comparison [P.data.Bounds] (ha : Canonical A) {a : ℝ} (hb : Balanced P a)
    (h₁ : 0 < (P.rate:ℝ)) (h₂ : (P.rate:ℝ) = 3*a/2) (h₃ : 2*(P.rate:ℝ) ≤ β)
    (hc : design.Covers E (diag E) P.rate) :
    E.difference P.rate a ≤ 0 := by
  have h₄ : E.warning.prior = (diag E).warning.prior := by
    rw [diag_warning,diag_prior]
  have hw := Match.of_prior (h.power 1) ((diag_cal E).power 1) h₄ (safe_warning hp h₃)
  have ht := passed h he hp hs hw.left.rate ha
  exact Split.Design.sufficient h hp h₁ h₂ hb hc
    (Bands.positive Curvature.size ha hw (h.power 1) ((diag_cal E).power 1) ht)

end ThreeSat.Batch
