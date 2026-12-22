module
public import ThreeSat.Survey.Propagate
import all ThreeSat.Survey.Propagate
public import ThreeSat.Law.Convex
import all ThreeSat.Law.Convex
@[expose] public section


/-! A summable majorant for the cost of forgetting the exterior,
up to an error that vanishes for each fixed depth. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path Function
namespace Scheme
variable (S : Scheme)

theorem across (b : Bool) (n : ℕ) (x y z : Hist) :
    ((S.build n).line b x y).hellinger ((S.build n).line b x z) ≤
      8*(S.mismatch b n x y + S.mismatch b n x z) +
      4*(S.ideal b n x y).hellinger (S.ideal b n x z) := by
  let L := (S.build n).line b x
  let R := S.ideal b n x
  have he := (L y).hel_triangle (R y) (L z)
  have hh := (R y).hel_triangle (R z) (L z)
  have hu := (R z).hel_range (L z)
  rw [Law.tv_comm] at hu
  change (L y).hellinger (L z) ≤ 8*((L y).tv (R y)+(L z).tv (R z))+4*(R y).hellinger (R z)
  linarith only [he,hh,hu.2,((L y).hel_range (R y)).2,((L y).tv_range (R y)).1]

theorem across_renew {B : ℝ} (hb : S.Children B) (b : Bool) {n d : ℕ} (hd : d ≤ n)
    (x : Hist) {t : ℝ} (ht : 0 < t) :
    swapCost S.toFrame (!b) n d (compare ((S.build n).line b x)) ≤
      16*(t*(S.history (!b) n).E (S.mismatch b n x)+B^d/t) + 12*S.wave 0 (!b) d clip := by
  refine (swapCost_mono _ (!b) n d (S.across b n x)).trans ?_
  rw [swapCost_add,swapCost_scale,swapCost_scale]
  refine add_le_add ?_ ?_
  · have hh := swapCost_loss _ hb (!b) hd (S.mismatch b n x) (fun y => Law.tv_range _ _) ht
    linarith only [hh]
  · have hh := S.ideal_hel b hd x
    unfold compare at hh
    linarith only [hh]

theorem far {B : ℝ} (hb : S.Children B) (b : Bool) {n d : ℕ} (hd : d ≤ n)
    (H : Plant.Advice) {t : ℝ} (ht : 0 < t) :
    (S.build n).term H b d ≤
      64 * (t*S.editCost b+B^d/t) + 48*S.wave 0 (!b) d clip := by
  refine ((S.build n).far H b d).trans (le_trans
    (mul_le_mul_of_nonneg_left (Law.E_mono (S.history b n)
      (fun x => S.across_renew hb b hd x ht)) (by norm_num)) ?_)
  simp only [Law.E_add,Law.E_const,Law.E_scale]
  linarith only [mul_le_mul_of_nonneg_left (S.crossing_error b n) ht.le]

end Scheme
end ThreeSat.Survey
