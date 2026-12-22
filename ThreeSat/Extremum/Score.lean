module
public import ThreeSat.Extremum.Variation
import all ThreeSat.Extremum.Variation
@[expose] public section


/-! Termwise derivatives, and a summable envelope independent of the
refinement as long as the law of the prior stays fixed. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


variable {E D A : Experiment} {P : Process} {t r : ℝ}

def score (P : Process) (E : Experiment) (m : Index) :=
  weight m.1 * (E.field P.rate).deficit m.1 m.2 ^ 2 - 2*(P.rate:ℝ) * E.bill m

theorem score_sum (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*r/2) :
    HasSum (score P E) (E.difference P.rate r) := by
  rw [Experiment.identity h hp hr]
  exact (E.field P.rate).square_sum.sub ((Experiment.bill_sum h).mul_left _)

def slopeScore (P : Process) (E D A : Experiment) (m : Index) :=
  let v := input E D A
  4*(P.rate:ℝ)*(A.remaining m * v m -
    (A.field P.rate).remaining m * push (A.field P.rate) v m)

def arc (P : Process) (E D : Experiment) (m : Index) (t : ℝ) :=
  weight m.1 * track E D P.rate m t ^ 2 -
    2*(P.rate:ℝ)*(weight m.1 *
      price (E.b (m.2+1)) (Thin.line E.c D.c t (m.1+2) m.2))

theorem arc_eq (hp : E.prior = D.prior) (ht : t ∈ Icc (0:ℝ) 1) (P : Process) (m : Index) :
    arc P E D m t = score P (blend E D ht) m := by
  simp only [arc,score,track_eq _ _ _ _ ht,Experiment.bill,Experiment.b,blend_prior hp ht,blend_c]

theorem price_deriv (b : ℝ) {u : ℝ → ℝ} {a : ℝ} (h : HasDerivAt u a t) :
    HasDerivAt (fun s => price b (u s)) (-2 * (b-u t) * (u t*a)) t := by
  convert! ((((h.const_sub b).pow 2).mul ((h.const_mul 2).const_add b)).div_const 3) using 1
  norm_num
  ring

theorem slope_at (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (P : Process) (m : Index) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (arc P E D m) (slopeScore P E D (blend E D ht) m) t := by
  have ha := ((track_deriv h d hp P.rate m ht).pow 2).const_mul (weight m.1)
  have he : HasDerivAt (fun s => Thin.line E.c D.c s (m.1+2) m.2) (turn E D m) t := by
    convert! (((hasDerivAt_id' t).const_sub 1).mul_const (E.c (m.1+2) m.2)).add
      ((hasDerivAt_id' t).mul_const (D.c (m.1+2) m.2)) using 1
    unfold turn; ring
  have hb := ((price_deriv (E.b (m.2+1)) he).const_mul (weight m.1)).const_mul (2*(P.rate:ℝ))
  convert! ha.sub hb using 1
  rw [slopeScore,track_eq E D _ _ ht,Experiment.remaining,blend_cal h d hp ht,Experiment.b,
    blend_prior hp ht,← blend_c E D ht]
  unfold Experiment.remaining Experiment.deficit
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  simp only [input]
  unfold Experiment.b
  ring

def major (E : Experiment) (m : Index) := weight m.1 * E.b (m.2+1)

theorem major_nn (E : Experiment) (m : Index) : 0 ≤ major E m :=
  mul_nonneg (weight_pos _).le (moment_nonneg _ _)

theorem major_sum (E : Experiment) : Summable (major E) := by
  have hb : HasSum E.b (∫ p, xGap p ∂E.law) :=
    positive_sum E.b_mean (fun n p => pow_nonneg (xr _).1 _) E.finite
      (fun p => hasSum_geometric_of_lt_one (xr p).1 (xr p).2)
  exact weight_sum.summable.mul_of_nonneg ((summable_nat_add_iff 1).mpr hb.summable)
    (fun j => (weight_pos j).le) (fun _ => moment_nonneg _ _)

theorem rem_le (h : E.Calibrated) (m : Index) : E.remaining m ≤ major E m := by
  unfold Experiment.remaining major
  rw [h]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (E.c_range _ _).1) (weight_pos _).le

theorem major_eq (he : E.prior = D.prior) : major E = major D := by
  funext m; rw [major,major,Experiment.b,Experiment.b,he]

theorem score_bound (h : E.Calibrated) (P : Process) (m : Index) :
    |score P E m| ≤ major (E.field P.rate) m + 2*(P.rate:ℝ)*major E m := by
  let W := E.field P.rate
  have hh : W.Calibrated := (h.power 1).sign _
  unfold score
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _))]
    refine le_trans ?_ (rem_le hh m)
    have he := W.deficit_nn m.1 m.2
    exact mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_of_le_one_right he ((W.deficit_le _ _).trans (W.c_range _ _).2))
      (weight_pos _).le
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (E.bill_nn _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : E.b (m.2+1) ≤ 1 := (h _).symm.le.trans (E.c_range _ _).2
    have hc := (E.c_range (m.1+2) m.2).2
    rw [Experiment.bill,major,price]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
    rw [mul_div_assoc]
    refine (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [he,hc])).trans ?_
    have hw := (E.c_upper (m.1+1) m.2).trans_eq (h m.2)
    have hv := (E.c_range (m.1+2) m.2).1
    rw [sq]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hw)
      ((sub_le_self _ hv).trans he)).trans (sub_le_self _ hv)

end ThreeSat.Extremum
