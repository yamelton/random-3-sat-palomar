module
public import ThreeSat.Approximation.Sequence
import all ThreeSat.Approximation.Sequence
public import ThreeSat.Weak.Operator
import all ThreeSat.Weak.Operator
@[expose] public section


/-! Continuity on the actual half-open message space. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open Path Stability

@[fun_prop] theorem U_cont : Continuous U := continuous_subtype_val.comp message_cont
@[fun_prop] theorem W_cont : Continuous W := U_cont.comp continuous_swap

@[fun_prop] theorem raise_cont : Continuous (fun z : Pair × Couple => Path.raise z.1 z.2) := by
  unfold Path.raise raiseMsg inc Stability.free
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun z => ((legal z.1).swap.denom z.2.1.property).ne'
  · fun_prop
  · fun_prop
  · exact fun z => ((legal z.1).swap.denom z.2.2.property).ne'

@[fun_prop] theorem lower_cont : Continuous (fun z : Pair × Couple => Path.lower z.1 z.2) := by
  unfold Path.lower lowerMsg dec
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun z => ((legal z.1).denom z.2.1.property).ne'
  · fun_prop
  · fun_prop
  · exact fun z => ((legal z.1).denom z.2.2.property).ne'

theorem slot_cont : Continuous (fun z : Msg × Couple => slot z.1 z.2) := by
  unfold slot; fun_prop

theorem clip_cont : Continuous clip := by
  have hc : Continuous logGap := by
    unfold logGap
    exact (Continuous.log (by fun_prop) fun x => (sub_pos.mpr x.2.2).ne').neg
  exact continuous_const.min (((hc.comp continuous_fst |>.sub (hc.comp continuous_snd)).pow 2).add
    (by unfold radial; fun_prop : Continuous radial))

def Diagonal (f : Test) := ∀ x : Msg, f (x,x) = 0

theorem diff_diagonal : Diagonal diff := by intro x; simp [diff]
theorem clip_diagonal : Diagonal clip := by intro x; simp [clip,distance,logCost,radial]

theorem diff_le_dist (s : Couple) : diff s ≤ 4*distance s := by
  have hm : (√s.1.val+√s.2.val)^2 ≤ 4 := by
    have hu := Real.sqrt_le_sqrt s.1.2.2.le
    have hv := Real.sqrt_le_sqrt s.2.2.2.le
    rw [Real.sqrt_one] at hu hv
    exact (pow_le_pow_left₀ (by positivity) (show √s.1.val+√s.2.val ≤ 2 by linarith) 2).trans
      (by norm_num)
  rw [diff,← rad_eq s.1.2.1 s.2.2.1,mul_comm (rad _ _)]
  exact mul_le_mul hm (le_add_of_nonneg_left (show 0 ≤ logCost s from sq_nonneg _))
    (rad_nonneg _ _) (by norm_num)

theorem clip_le_dist (s : Couple) : clip s ≤ 4*distance s :=
  (min_le_right _ _).trans (le_mul_of_one_le_left (distance_nonneg _) (by norm_num))

theorem diff_varies : Vary (fun _ => diff) diff 1 :=
  Vary.fixed (by unfold diff; fun_prop) fun s => (abs_of_nonneg (hn s)).trans_le (diff_le s)

theorem clip_varies : Vary (fun _ => clip) clip 1 :=
  Vary.fixed clip_cont fun s => (abs_of_nonneg (clip_ok s).1).trans_le (clip_ok s).2

end ThreeSat.Approximation
