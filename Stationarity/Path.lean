module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section


/-!
The variable term along a segment of clause-message laws. The hypotheses are
ordinary first and second derivatives on the open interval and continuity up
to its ends. There is no assumption of a Taylor formula or of a score sign.
-/

open Set MeasureTheory intervalIntegral
noncomputable section
namespace Stationarity

structure Curve where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  V : ℝ → ℝ
  continuous : ContinuousOn value (Icc 0 1)
  continuous' : ContinuousOn slope (Icc 0 1)
  continuous'' : ContinuousOn V (Icc 0 1)
  first : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt value (slope t) t
  second : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt slope (V t) t

namespace Curve
variable (C : Curve)

def remainder := ∫ t in (0:ℝ)..1, (1 - t) * C.V t

theorem slope_change : (∫ t in (0:ℝ)..1, C.V t) = C.slope 1 - C.slope 0 :=
  integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuous' C.second
    (C.continuous''.intervalIntegrable_of_Icc zero_le_one)

theorem taylor : C.remainder = C.value 1 - C.value 0 - C.slope 0 := by
  let G := fun t => C.value t + (1 - t) * C.slope t
  have hc : ContinuousOn G (Icc 0 1) :=
    C.continuous.add ((continuousOn_const.sub continuousOn_id).mul C.continuous')
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G ((1-t)*C.V t) t := by
    intro t ht
    have h := (C.first t ht).add (((hasDerivAt_id' t).const_sub 1).mul (C.second t ht))
    convert h using 1
    ring
  have he : ContinuousOn (fun t => (1-t)*C.V t) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul C.continuous''
  unfold remainder
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
    (he.intervalIntegrable_of_Icc zero_le_one)]
  dsimp [G]
  ring

theorem remainder_nonneg (hV : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ C.V t) :
    0 ≤ C.remainder :=
  integral_nonneg zero_le_one fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (hV t ht)

theorem right_tangent (hV : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ C.V t) :
    C.value 1 - C.value 0 ≤ C.slope 1 := by
  have h : C.remainder ≤ ∫ t in (0:ℝ)..1, C.V t := by
    have he : ContinuousOn (fun t => (1-t)*C.V t) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul C.continuous''
    apply integral_mono_on zero_le_one (he.intervalIntegrable_of_Icc zero_le_one)
      (C.continuous''.intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    exact mul_le_of_le_one_left (hV t ht) (sub_le_self 1 ht.1)
  rw [C.slope_change,C.taylor] at h
  linarith

end Curve
end Stationarity

