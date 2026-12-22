module
public import TrackMidpoint.HighCharge
import all TrackMidpoint.HighCharge
public import ThreeSat.Batch.Endpoint
import all ThreeSat.Batch.Endpoint
@[expose] public section


/-! Propagate the improved endpoint comparison through the price
and the measured quadratic form. The analytic implication is separated
from the inherited Phase estimates and finite sample partition. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace BypassHigh
open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Polarized ThreeSat.Coordinate ThreeSat.Analytic
open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric
open ThreeSat.Enclosure ThreeSat.Mesh ThreeSat.Blind
open ThreeSat.Discount ThreeSat.Weights
open ThreeSat.Spectrum (Densities)
open ThreeSat.Split (chordWeight)

set_option Elab.async false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem close_level {E : Experiment} {P : Process} (h : E.Calibrated)
    (hp : E.prior = P.data.ν) (hp' : Curvature.Prior E)
    (hs : Curvature.shortfall E.warning ≤ 58512/10^8)
    (s : Front) (t : Rear) :
    level E.warning P.rate s t ≤ level (diag E).warning P.rate s t +
      2*(P.rate:ℝ)*(26/10000)*Curvature.coeff s := by
  obtain ⟨c,hc,hm⟩ := charge_small h hp hp' hs
  have hh := (Curvature.upper_out (E:=E.warning) (h.power 1) hm s t).trans
    (mul_le_mul_of_nonneg_left hc (by unfold Curvature.coeff; positivity))
  rw [level,level,diag_warning]
  linarith only [mul_le_mul_of_nonneg_left hh P.rate.coe_nonneg]

theorem moved {P : Process} {E : Experiment} (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hp' : Curvature.Prior E) (hs : Curvature.shortfall E.warning ≤ 58512/10^8)
    (hr : 2*(P.rate:ℝ) ≤ 13) (p q : Pick) :
    level E.warning P.rate (rowS 20 p) (rowT 20 q) ≤
      level (diag E).warning P.rate (rowS 20 p) (rowT 20 q)+Discount.shift p := by
  apply (close_level h hp hp' hs _ _).trans
  apply add_le_add_right
  have hh := mul_le_mul hr (coeff_cap p) (norm_nonneg _) (by norm_num)
  rw [Discount.shift]
  linarith only [hh]

/-- Tabulated exponential bounds and a decomposition of the retained sample sum. -/
structure Estimates (E : Experiment) (r : ℝ≥0) : Prop where
  samples : ∀ f : Pick → ℝ, ∑ p ∈ retained, f p = ∑ u ∈ Batch.all, f u.2
  capped : ∀ {p q : Pick} {i j : ℕ}, j < G → p ∈ block i → q ∈ block j →
    exp (level E r (rowS 20 p) (rowT 20 q)) ≤ real (Discount.read tab (capIndex i j) 0)
  bounded : ∀ {j k : ℕ}, j < 8 → k ≤ 160 →
    Phase.value E.prior r (Phase.arg 20 j k) ≤ 0 →
    exp (Phase.value E.prior r (Phase.arg 20 j k)) ≤ real (Discount.read tab j k)
  base : ∀ {p q : Pick} {i j : ℕ}, i < G → j < G → p ∈ block i → q ∈ block j →
    exp (level (diag E) r (rowS 20 p) (rowT 20 q)) ≤ real (Discount.read tab (Discount.mode i+Discount.mode j) 0)

def measured (T : Split.Design) (A : Densities) (y : Split.Vector) :=
  ∑ u ∈ Batch.all, ∑ v ∈ Batch.all, 2*Batch.mass A u v*T.form y (rowS 20 u.2,rowT 20 v.2)^2

variable {E : Experiment} {p q : Pick} {i j : ℕ} {P : Process}

section Implication
variable (h : E.Calibrated) (he : Estimates E.warning P.rate)
  (hp : E.prior = P.data.ν) (hp' : Curvature.Prior E)
  (hs : Curvature.shortfall E.warning ≤ 58512/10^8) (hr : 2*(P.rate:ℝ) ≤ 13)
include h he hp hp' hs hr

theorem charge_from (hi : i < G) (hj : j < G) (ha : p ∈ block i) (hb : q ∈ block j) :
    chordWeight E.warning (diag E).warning P.rate (rowS 20 p,rowT 20 q) ≤
      real (Discount.charge tab moves i j) := by
  have hc := he.capped hj ha hb
  rw [chordWeight,Discount.charge]
  dsimp only
  split
  next h' =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h'
    have h₀ : p = Discount.coord i := Discount.fixed ha (by omega)
    have h₁ : q = Discount.coord j := Discount.fixed hb (by omega)
    subst p q
    have hu : exp (level (diag E).warning P.rate (rowS 20 (Discount.coord i)) (rowT 20 (Discount.coord j))) ≤
        real (Discount.read tab (Discount.mode i + Discount.mode j) ((1+Discount.index i+Discount.index j).natAbs*2)) := by
      have hh := level_nonpos (diag_cal E.warning) P.rate (rowS 20 (Discount.coord i)) (rowT 20 (Discount.coord j))
      rw [diag_warning]
      rw [show (20:ℝ)=↑(20:ℕ) by norm_num,Phase.axis] at hh ⊢
      exact he.bounded h'.1 h'.2 hh
    refine blend_ok hu (min_ok hc ?_)
    have hw := Real.exp_le_exp.mpr (BypassHigh.moved h hp hp' hs hr (Discount.coord i) (Discount.coord j))
    rw [Real.exp_add] at hw
    exact hw.trans ((mul_le_mul hu (shift_ok hi) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans hu)).trans (ceil_mul _ _))
  rw [diag_warning]
  exact blend_ok (he.base hi hj ha hb) hc

theorem price_from (T : Split.Design) (hτ : T.τ = 282/1000)
    (hi : i < G) (hj : j < G) (ha : p ∈ block i) (hb : q ∈ block j) :
    real (Discount.price tab moves i j) ≤ Bands.price T E.warning
      (diag E).warning P.rate (rowS 20 p,rowT 20 q) := by
  rw [Bands.price,Bands.minor,Split.Design.cap,hτ]
  exact reduce_ok (Split.weight_mem (h.power 1) ((diag_cal E).power 1) _ _)
    (charge_from h he hp hp' hs hr hi hj ha hb)

theorem measured_from (T : Split.Design) (hτ : T.τ = 282/1000) (A : Densities) (y : Split.Vector) :
    measured T A y ≤ kept A 20 (Bands.part T E.warning (diag E).warning P.rate y)
      retained retained := by
  rw [measured,kept,he.samples]
  refine Batch.sum_all fun u hi ha => ?_
  rw [he.samples]
  refine Batch.sum_all fun v hj hb => ?_
  have hw := mul_le_mul_of_nonneg_left (price_from h he hp hp' hs hr T hτ hi hj ha hb)
    (mul_nonneg (s_nn _ (by norm_num : (0:ℝ)<20) A u.2) (t_nn 20 (by norm_num) A v.2))
  rw [Batch.mass,Batch.W,Bands.part]
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg
    (T.form y (rowS 20 u.2,rowT 20 v.2)))]

end Implication

#print axioms close_level
#print axioms moved
#print axioms charge_from
#print axioms price_from
#print axioms measured_from

/-- This bridge uses the inherited Phase and sample certificates. Its
computational dependencies are discharged by the final conversion. -/
theorem estimates_of {r : ℝ≥0} (ha : E.Calibrated) (he : Phase.Input E.prior r) :
    Estimates E r :=
  ⟨Batch.samples,Discount.cap_ok he ha,Discount.upper he,Discount.basic he⟩

section Application
variable (h : E.Calibrated) (he : Phase.Input E.warning.prior P.rate)
  (hp : E.prior = P.data.ν) (hp' : Curvature.Prior E)
  (hs : Curvature.shortfall E.warning ≤ 58512/10^8) (hr : 2*(P.rate:ℝ) ≤ 13)
include h he hp hp' hs hr

theorem charge_ok (hi : i < G) (hj : j < G) (ha : p ∈ block i) (hb : q ∈ block j) :
    chordWeight E.warning (diag E).warning P.rate (rowS 20 p,rowT 20 q) ≤
      real (Discount.charge tab moves i j) :=
  charge_from h (estimates_of (h.power 1) he) hp hp' hs hr hi hj ha hb

theorem price_ok (T : Split.Design) (hτ : T.τ = 282/1000)
    (hi : i < G) (hj : j < G) (ha : p ∈ block i) (hb : q ∈ block j) :
    real (Discount.price tab moves i j) ≤ Bands.price T E.warning
      (diag E).warning P.rate (rowS 20 p,rowT 20 q) :=
  price_from h (estimates_of (h.power 1) he) hp hp' hs hr T hτ hi hj ha hb

theorem measured_le (T : Split.Design) (hτ : T.τ = 282/1000) (A : Densities) (y : Split.Vector) :
    measured T A y ≤ kept A 20 (Bands.part T E.warning (diag E).warning P.rate y)
      retained retained :=
  measured_from h (estimates_of (h.power 1) he) hp hp' hs hr T hτ A y
end Application

end BypassHigh
