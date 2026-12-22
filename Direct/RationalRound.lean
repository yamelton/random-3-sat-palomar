module
public import Direct.Grid
import all Direct.Grid
@[expose] public section


/-! Round both the atoms and their masses down. Positive moments can
only decrease. The residual probability at zero leaves them unchanged. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

open OAI.DilutedSpinGlass
open ThreeSat.Upper (grid point)
variable (ν : Survey) (k d : ℕ)

def approx : Grid :=
  ⟨k,d,fun i => ⌊(grid (ν : Measure Message) k).law.weight i*(d+1:ℝ)⌋₊⟩

theorem rounded_le (i : Fin (k+1)) :
    (approx ν k d).weight i ≤ (grid (ν : Measure Message) k).law.weight i := by
  unfold Grid.weight
  rw [div_le_iff₀ (by dsimp [approx]; positivity)]
  exact Nat.floor_le (mul_nonneg ((grid (ν : Measure Message) k).law.nonneg i) (by positivity))

theorem approx_valid : (approx ν k d).valid := by
  let G := approx ν k d
  let P := (grid (ν : Measure Message) k).law
  have h : ∑ i, G.weight i ≤ 1 :=
    (sum_le_sum (fun i _ => rounded_le ν k d i)).trans_eq P.total
  unfold Grid.weight at h
  rw [← sum_div,div_le_one (by positivity)] at h
  change G.valid
  unfold Grid.valid
  exact_mod_cast h

theorem rounded_limit (i : Fin (k+1)) :
    Tendsto (fun n => (approx ν k n).weight i) atTop
      (𝓝 ((grid (ν : Measure Message) k).law.weight i)) := by
  let w := (grid (ν : Measure Message) k).law.weight i
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)).const_div_atTop 1
  have hs : Tendsto (fun n : ℕ => w - 1/(n+1:ℝ)) atTop (𝓝 w) := by
    simpa [Function.comp_def] using ht.const_sub w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
    ?_ (fun n => rounded_le ν k n i)
  intro n
  change w - 1/(n+1:ℝ) ≤ (⌊w*(n+1:ℝ)⌋₊ : ℝ)/(n+1:ℝ)
  rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [Nat.lt_floor_add_one (w*(n+1:ℝ))]

theorem approx_dom (j : ℕ) :
    (approx ν k d).M j ≤ moment ν j := by
  apply le_trans _ (ThreeSat.Upper.grid_dominated (ν : Measure Message) k j)
  cases j with
  | zero =>
    rw [Grid.M_zero]
    simp [Trial.moment]
  | succ j =>
    rw [Grid.M_succ,Trial.moment,FiniteLaw.expect]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (rounded_le ν k d i)
      (pow_nonneg (ThreeSat.Upper.point_unit k i).1 _))

theorem approx_limit (j : ℕ) :
    Tendsto (fun n => (approx ν k n).M j) atTop
      (𝓝 ((grid (ν : Measure Message) k).moment j)) := by
  cases j with
  | zero =>
    simp [Grid.M_zero, Trial.moment]
  | succ j =>
    simp only [Grid.M_succ,Trial.moment,FiniteLaw.expect]
    apply tendsto_finset_sum
    intro i _
    exact (rounded_limit ν k i).mul_const _

end Random3SAT.RationalTest
