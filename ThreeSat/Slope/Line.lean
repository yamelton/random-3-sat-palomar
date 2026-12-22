module
public import ThreeSat.Slope.Bound
import all ThreeSat.Slope.Bound
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint


def hi (w : Up) := lift w.top Z
def err (w : Up) := lift w.err Z

theorem HoldsUp.nonneg {x : ℝ} {a : Up} (h : HoldsUp a x) : 0 ≤ Slope.err a :=
  (sub_nonneg.mpr h.bound).trans h.err

theorem HoldsUp.abs {x : ℝ} {a : Up} (h : HoldsUp a x) :
    |x-hi a| ≤ Slope.err a := by
  rw [hi,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.bound)]
  exact h.err

def lin (a b : Up) := hi a * (hi b-1)
def con (a b : Up) (p : ℝ) := hi a * (hi b-1-p)
def debt (x : Fixed) (a : Up) :=
  hi x.eu*err a + err x.eu*|hi a-1| + |lin x.eu a| * lift x.e R

theorem product_line {x p : ℝ} {a b : Up}
    (hu : HoldsUp a (exp x)) (hv : HoldsUp b (exp p)) :
    |exp x * (exp p - 1) - lin a b| ≤ hi a*err b + err a*|hi b-1| := by
  have he : exp x * (exp p - 1) - lin a b =
      exp x*(exp p-hi b)+(exp x-hi a)*(hi b-1) := by unfold lin; ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos x)]
  exact add_le_add (mul_le_mul hu.bound hv.abs (abs_nonneg _) ((exp_pos _).le.trans hu.bound))
    (mul_le_mul_of_nonneg_right hu.abs (abs_nonneg _))

variable {u p : ℝ} {x : Fixed} {a : Up}

theorem Base.due (h : Base u x) (ha : HoldsUp a (exp p)) :
    |exp u*(exp p-1)-lin x.eu a| ≤ debt x a := by
  let r := exp (u-lift x.u R)
  have hr : r ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr h.above)
  have hs : 1-r ≤ lift x.e R := by
    refine le_trans (le_min ?_ ?_) h.close
    · exact sub_le_self _ (exp_pos _).le
    linarith only [Real.add_one_le_exp (u-lift x.u R)]
  have he : exp u*(exp p-1)-lin x.eu a =
      r*(exp (lift x.u R)*(exp p-1)-lin x.eu a) + lin x.eu a*(r-1) := by
    rw [mul_sub r,← mul_assoc r (exp _) _]
    rw [show r*exp (lift x.u R) = exp u by unfold r; rw [← exp_add,sub_add_cancel]]
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonpos (sub_nonpos.mpr hr),neg_sub]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (product_line h.up ha))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

theorem Base.con (h : Base u x) (ha : HoldsUp a (exp p)) :
    gap (u+p) u ≤ Slope.con x.eu a p := by
  have he : exp u ≤ hi x.eu := (exp_le_exp.mpr h.above).trans h.up.bound
  have hp := sub_nonneg.mpr (Real.add_one_le_exp p)
  rw [gap,exp_add,add_sub_cancel_left,Slope.con]
  refine le_trans (show exp u*exp p-exp u-p*exp u ≤ exp u*(exp p-1-p) by linarith) ?_
  exact mul_le_mul he (by linarith only [show exp p ≤ hi a from ha.bound])
    (by linarith only [hp]) ((exp_pos u).le.trans he)

end ThreeSat.Slope
