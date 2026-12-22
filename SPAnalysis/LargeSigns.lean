module
public import SPAnalysis.LargeSignEstimates
import all SPAnalysis.LargeSignEstimates
public import SPAnalysis.LargePointSlope
import all SPAnalysis.LargePointSlope
public import SPAnalysis.OrdinaryCommon
import all SPAnalysis.OrdinaryCommon
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace SurveyPropagation.Common

private theorem large_bracket {k : ℕ} (hk : 11 ≤ k) :
    let t := Real.log 2 / p k - (1+Real.log 2)/2
    let shift := (k:ℝ)^2*p k
    bracket k = (t-(2/3)*shift,t-(1/10)*shift) := by
  have no : SPA.trials.find? (fun r => r.k == k) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    have sm : r.k ≤ 10 := by
      simp only [SPA.trials,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h|h|h|h|h|h|h|h <;> subst r <;> decide
    simp [show r.k ≠ k by omega]
  rw [bracket,no]
  have eqn : Real.log 2 / p k = (2:ℝ)^k*Real.log 2 := by
    simp [p,div_eq_mul_inv,mul_comm]
  rw [eqn]
  rfl

private theorem point_secants {k : ℕ} (hk : 11 ≤ k) {a b : ℝ}
    (ha : a ∈ domain k) (hb : b ∈ domain k) (hab : a < b) :
    let f := fun t : ℝ => score k (by omega) t.toNNReal initial
    (98/100:ℝ)*p k*(b-a) ≤ f b-f a ∧ f b-f a ≤ (103/100:ℝ)*p k*(b-a) := by
  let f := fun t : ℝ => score k (by omega) t.toNNReal initial
  have sub : Icc a b ⊆ domain k := Icc_subset_Icc ha.1 hb.2
  have diff (x : ℝ) (hx : x ∈ Icc a b) := (point_density_derivative hk (sub hx)).1
  obtain ⟨z,hz,eqn⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Ioo_subset_Icc_self hx))
  have slope := (point_density_derivative hk (sub (Ioo_subset_Icc_self hz))).2
  change (98/100:ℝ)*p k ≤ deriv f z ∧ deriv f z ≤ (103/100:ℝ)*p k at slope
  rw [eqn] at slope
  exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).mp slope.1,(div_le_iff₀ (sub_pos.mpr hab)).mp slope.2⟩

/-- The endpoint-sign obligation for every k above the eight printed
rows. These signs use only the defining ordinary convergence of a selection. -/
theorem large_signs {k : ℕ} (hk : 11 ≤ k) (η : ℝ → Law) (sel : isSelection k (by omega) η) :
    selectedScore k (by omega) η (bracket k).1 < 0 ∧
      0 < selectedScore k (by omega) η (bracket k).2 := by
  let t := Real.log 2/p k-(1+Real.log 2)/2
  let shift := (k:ℝ)^2*p k
  let l := (bracket k).1
  let r := (bracket k).2
  let f := fun v : ℝ => score k (by omega) v.toNNReal initial
  obtain ⟨lb,lr,ru⟩ := bracket_in_domain k (by omega)
  have hl : l ∈ domain k := ⟨lb.le,(lr.trans ru).le⟩
  have hr : r ∈ domain k := ⟨(lb.trans lr).le,ru.le⟩
  have sp : 0 < shift := by
    have hn : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    dsimp [shift,p]; positivity
  have bl : l = t-(2/3)*shift := congrArg Prod.fst (large_bracket hk)
  have br : r = t-(1/10)*shift := congrArg Prod.snd (large_bracket hk)
  have lt1 : l < t := by linarith only [bl,sp]
  have lt2 : r < t := by linarith only [br,sp]
  have ht : t ∈ domain k := by
    refine ⟨(hl.1.trans lt1.le),?_⟩
    have id : Real.log 2 / p k = (2:ℝ)^k*Real.log 2 := by simp [p,div_eq_mul_inv,mul_comm]
    dsimp [t]
    rw [id,rightDensity,if_neg (show k ≠ 3 by omega)]
    linarith only [Real.log_two_gt_d9]
  have cl := (point_secants hk hl ht lt1).1
  have cr := (point_secants hk hr ht lt2).2
  change (98/100:ℝ)*p k*(t-l) ≤ f t-f l at cl
  change f t-f r ≤ (103/100:ℝ)*p k*(t-r) at cr
  rw [show t-l = (2/3)*shift by linarith only [bl]] at cl
  rw [show t-r = (1/10)*shift by linarith only [br]] at cr
  obtain ⟨lo,hi⟩ := PointTrial.center_score_bounds k hk
  change (105/1000:ℝ)*(k:ℝ)^2*(p k)^2 < f t at lo
  change f t < (14/100:ℝ)*(k:ℝ)^2*(p k)^2 at hi
  have gap := fixed_point_score_gap hk hl (selection_mem (by omega) sel hl) (sel l hl).2.1
  change selectedScore k (by omega) η l - f l ≤ _ at gap
  have gain := initial_score_le_selected (by omega : 7 ≤ k) sel hr
  change f r ≤ selectedScore k (by omega) η r at gain
  have nn := mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg (p k))
  dsimp only [shift] at cr cl
  constructor
  · change selectedScore k (by omega) η l < 0; linarith only [cl,hi,gap,nn]
  · change 0 < selectedScore k (by omega) η r; linarith only [cr,lo,gain,nn]

end SurveyPropagation.Common

