module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Stationarity.Tree
import all Stationarity.Tree
@[expose] public section


/-! Insert a single independent clause at a fixed two-sign background.
After taking a difference of two calibrated clause laws with identical
prior marginals, the coefficient left in front of the clause cost is
exactly the physical density D/Z. Both posterior zeros are included. -/
open MeasureTheory Set
noncomputable section
namespace Stationarity.AddClause

theorem log_product (x y : ℝ) :
    x*y * Real.log (x*y) = x * (y * Real.log y) + y * (x * Real.log x) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

def base (z D a b : ℝ) (p : UnitI) :=
    (1-b*(p:ℝ))*(D*Real.log D)/(z*(1-a*(p:ℝ))) -
      Real.log z + (D/z-1)*Real.log (1-a*(p:ℝ))

def coeff (z D a b : ℝ) (p : UnitI) :=
    -b * (D*Real.log D)/(z*(1-a*(p:ℝ)))

def updated (z D a b : ℝ) (p : Square) :=
  bracket (z*(1-a*(p.1:ℝ))) (D*(1-b*(p.2:ℝ)))

def localCost (a b : ℝ) (p : Square) := bracket (1-a*(p.1:ℝ)) (1-b*(p.2:ℝ))

variable {z a : ℝ} (D b : ℝ) (hz : 0 < z) (ha : a ∈ Ico (0:ℝ) 1)

include ha in
theorem pos (x : UnitI) : 0 < 1-a*(x:ℝ) :=
  sub_pos.mpr ((mul_le_of_le_one_right ha.1 x.property.2).trans_lt ha.2)

include hz ha in
theorem split (p : Square) :
    updated z D a b p = D/z * localCost a b p + base z D a b p.1 +
      ((p.2:ℝ)-p.1)*coeff z D a b p.1 := by
  unfold updated localCost bracket base coeff
  have hn := (pos ha p.1).ne'
  rw [log_product D, Real.log_mul hz.ne' hn]
  field_simp
  ring

include hz ha in
theorem cancellation {Q : Law} (hc : Calibrated (Q : Measure Square)) :
    (∫ p, updated z D a b p ∂(Q : Measure Square)) =
    D/z * (∫ p, localCost a b p ∂(Q : Measure Square)) +
      ∫ x, base z D a b x ∂(Q : Measure Square).map Prod.fst := by
  have hn : ∀ x : UnitI, z*(1-a*(x:ℝ)) ≠ 0 := fun x => mul_ne_zero hz.ne' (pos ha x).ne'
  have hb : Continuous (base z D a b) := by
    unfold base
    exact (Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) hn) continuous_const).add
      (continuous_const.mul (Continuous.log (by fun_prop) (fun x => (pos ha x).ne')))
  have he : Continuous (coeff z D a b) :=
    Continuous.div continuous_const (by fun_prop) hn
  have hl : Continuous (localCost a b) := by
    unfold localCost bracket
    have m : Continuous (fun p : Square => 1-a*(p.1:ℝ)) := by fun_prop
    have n : Continuous (fun p : Square => 1-b*(p.2:ℝ)) := by fun_prop
    exact (Continuous.div ((Real.continuous_mul_log).comp n) m
      (fun p => (pos ha p.1).ne')).sub
        (Continuous.log m (fun p => (pos ha p.1).ne'))
  have hi {f : Square → ℝ} (h : Continuous f) : Integrable f (Q : Measure Square) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he' : StronglyMeasurable[priorInfo] (fun p : Square => coeff z D a b p.1) :=
    (he.measurable.comp (comap_measurable Prod.fst)).stronglyMeasurable
  obtain ⟨hg,h0⟩ := affine_cancels hc he' (hi (he.comp continuous_fst))
  simp_rw [split D b hz ha]
  have hi1 := (hi hl).const_mul (D/z)
  have hi2 : Integrable (fun p : Square => base z D a b p.1) (Q : Measure Square) :=
    hi (hb.comp continuous_fst)
  have hi3 : Integrable (fun p : Square => D/z * localCost a b p + base z D a b p.1)
      (Q : Measure Square) := hi1.add hi2
  rw [integral_add hi3 hg,h0,add_zero, integral_add hi1 hi2, integral_const_mul,
    integral_map measurable_fst.aemeasurable hb.aestronglyMeasurable]

include hz ha in
theorem signed_insertion {Q R : Law} (hc : Calibrated (Q : Measure Square))
    (hr : Calibrated (R : Measure Square)) (he : (Q : Measure Square).map Prod.fst =
      (R : Measure Square).map Prod.fst) :
    (∫ p, updated z D a b p ∂(R : Measure Square)) -
      (∫ p, updated z D a b p ∂(Q : Measure Square)) =
    D/z * ((∫ p, localCost a b p ∂(R : Measure Square)) -
      ∫ p, localCost a b p ∂(Q : Measure Square)) := by
  rw [cancellation D b hz ha hc,cancellation D b hz ha hr,he]
  ring

end Stationarity.AddClause
