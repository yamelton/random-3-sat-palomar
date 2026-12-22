module
public import ThreeSat.Discount.Move
import all ThreeSat.Discount.Move
public import ThreeSat.Discount.Integer
import all ThreeSat.Discount.Integer
@[expose] public section


/-! Every member of a pair of sample groups realizes at least
the certified amount in the complementary quadratic form. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Discount

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind


open ThreeSat.Curvature (design)
open ThreeSat.Split (chordWeight)

def capIndex (i j : ℕ) := mode j+(if mode i=0 then 0 else 1)

variable {E : Experiment} {r : ℝ≥0} {p q : Pick} {i j : ℕ}

theorem cap_ok (he : Phase.Input E.prior r) (ha : E.Calibrated) (hj : j < G)
    (hp : p ∈ block i) (hq : q ∈ block j) :
    exp (level E r (rowS 20 p) (rowT 20 q)) ≤ real (read tab (capIndex i j) 0) := by
  refine (Real.exp_le_exp.mpr ?_).trans (ceiling he (j:=capIndex i j) (by
    have := block_mode hj; unfold capIndex; split <;> omega))
  unfold capIndex
  split
  · have hh : (rowT 20 q).val.re+1/2 = ((mode j+0:ℕ):ℝ)/2 := by
      change ((q.1:ℝ)-1)/2+1/2=_
      rw [in_mode hq]; push_cast; ring
    exact (level_cap ha _ _ _).trans_eq (congrArg (Analytic.ceiling E r) hh)
  next h =>
    have hh : (rowT 20 q).val.re+1 = ((mode j+1:ℕ):ℝ)/2 := by
      change ((q.1:ℝ)-1)/2+1=_
      rw [in_mode hq]; push_cast; ring
    have ht : 1 ≤ (rowS 20 p).val.re := by
      change 1 ≤ ((p.1:ℝ)+1)/2
      rw [in_mode hp]
      linarith [show (1:ℝ) ≤ mode i by exact_mod_cast Nat.pos_of_ne_zero h]
    exact (level_cap_one ha _ ht _).trans_eq (congrArg (Analytic.ceiling E r) hh)

theorem basic (he : Phase.Input E.prior r) (hi : i < G) (hj : j < G)
    (hp : p ∈ block i) (hq : q ∈ block j) :
    exp (level (diag E) r (rowS 20 p) (rowT 20 q)) ≤
      real (read tab (mode i+mode j) 0) := by
  rw [show (20:ℝ)=↑(20:ℕ) by norm_num,Phase.axis,in_mode hp,in_mode hq]
  exact (Real.exp_le_exp.mpr (Phase.ceiling_bound E r
    (w:=Phase.arg 20 (mode i+mode j) (Phase.plus p q)) (by
      change -1/2 ≤ (↑(mode i+mode j:ℕ):ℝ)/2; linarith [Nat.cast_nonneg (α:=ℝ) (mode i+mode j)]))).trans
        (ceiling he (by linarith [block_mode hi,block_mode hj]))

variable {P : Process} (h : E.Calibrated) (he : Phase.Input E.warning.prior P.rate)
  (hp : E.prior = P.data.ν) (hs : Curvature.shortfall E.warning ≤ 4/10000)
  (hr : 2*(P.rate:ℝ) ≤ 13)
include h he hp hs hr

theorem charge_ok (hi : i < G) (hj : j < G) (ha : p ∈ block i) (hb : q ∈ block j) :
    chordWeight E.warning (diag E).warning P.rate (rowS 20 p,rowT 20 q) ≤
      real (Discount.charge tab moves i j) := by
  have hc := cap_ok he (h.power 1) hj ha hb
  rw [chordWeight,Discount.charge]
  dsimp only
  split
  next h' =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h'
    have h₀ : p = coord i := fixed ha (by omega)
    have h₁ : q = coord j := fixed hb (by omega)
    subst p q
    have hu : exp (level (diag E).warning P.rate (rowS 20 (coord i)) (rowT 20 (coord j))) ≤
        real (read tab (mode i + mode j) ((1+index i+index j).natAbs*2)) := by
      have hh := level_nonpos (diag_cal E.warning) P.rate (rowS 20 (coord i)) (rowT 20 (coord j))
      rw [diag_warning]
      rw [show (20:ℝ)=↑(20:ℕ) by norm_num,Phase.axis] at hh ⊢
      exact upper he h'.1 h'.2 hh
    refine blend_ok hu (min_ok hc ?_)
    have hw := Real.exp_le_exp.mpr (moved h hp hs hr (coord i) (coord j))
    rw [Real.exp_add] at hw
    exact hw.trans ((mul_le_mul hu (shift_ok hi) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans hu)).trans (ceil_mul _ _))
  rw [diag_warning]
  exact blend_ok (basic he hi hj ha hb) hc

theorem price_ok (hi : i < G) (hj : j < G) (ha : p ∈ block i) (hb : q ∈ block j) :
    real (Discount.price tab moves i j) ≤ Bands.price design E.warning
      (diag E).warning P.rate (rowS 20 p,rowT 20 q) :=
  reduce_ok (Split.weight_mem (h.power 1) ((diag_cal E).power 1) _ _)
    (charge_ok h he hp hs hr hi hj ha hb)

end ThreeSat.Discount
