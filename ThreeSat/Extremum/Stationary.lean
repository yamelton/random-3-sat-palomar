module
public import ThreeSat.Extremum.FirstOrder
import all ThreeSat.Extremum.FirstOrder
@[expose] public section


/-! At a maximizer all mixed moments of the two experiments agree.
The derivative evaluated in the direction of the update is a sum
of nonnegative squares. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


variable {E : Experiment} {P : Process} {r : ℝ}

def next (h : E.Calibrated) (hp : E.prior = P.data.ν) :=
  update ((h.power 1).sign P.rate) (Experiment.field_prior hp)

theorem next_prior (h : E.Calibrated) (hp : E.prior = P.data.ν) :
    (next h hp).prior = P.data.ν := update_prior _ _
theorem next_cal (h : E.Calibrated) (hp : E.prior = P.data.ν) :
    (next h hp).Calibrated := update_cal _ _

theorem moment_pos (P : Process) (k : ℕ) : 0 < moment P.data.ν k := by
  rcases (moment_nonneg P.data.ν k).eq_or_lt with he|he
  · have hh := (integral_eq_zero_iff_of_nonneg (μ := P.data.ν)
      (fun z : Msg => pow_nonneg z.2.1 k) (int_message P.data.ν k)).mp he.symm
    have hu : moment P.data.ν 1 = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hh] with z hz
      change z.val ^ k = 0 at hz
      change z.val ^ 1 = 0
      rw [pow_one]
      exact by_contra fun hu => pow_ne_zero k hu hz
    linarith only [hu,P.stable.1.1]
  exact he

theorem c_pos (h : E.Calibrated) (hp : E.prior = P.data.ν) (i l : ℕ) :
    0 < E.c (i+2) l := by
  refine lt_of_lt_of_le ?_ (E.c_lower h (i+1) l)
  rw [Experiment.b,hp]
  exact moment_pos _ _

def increase (P : Process) (E D : Experiment) (m : Index) :=
  4*(P.rate:ℝ)*weight m.1*E.c (m.1+2) m.2*turn E D m^2

theorem increase_sum (h : E.Calibrated) (hp : E.prior = P.data.ν) :
    HasSum (increase P E (next h hp))
      (∑' m, slopeScore P E (next h hp) E m) := by
  let D := next h hp
  let v := input E D E
  have he := (rem_summable E (input_bound E D E)).hasSum
  have hh := adjoint ((h.power 1).sign P.rate) (Experiment.field_prior hp)
    (input_bound E D E)
  have hc := (he.sub hh).mul_left (4*(P.rate:ℝ))
  have hs : HasSum (slopeScore P E D E) _ := hc
  rw [hs.tsum_eq]
  have hw := (rem_summable D (input_bound E D E)).hasSum
  apply ((he.sub hw).mul_left (4*(P.rate:ℝ))).congr_fun
  intro m
  have hu : D.c 1 m.2 = E.c 1 m.2 := by
    rw [next_cal h hp,h,Experiment.b,Experiment.b,next_prior,hp]
  change increase P E D m = _
  unfold increase Experiment.remaining input turn
  rw [hu]
  ring

theorem stationary (h : E.Calibrated) (hp : E.prior = P.data.ν) (hr : (P.rate:ℝ) = 3*r/2)
    (hpos : 0 < (P.rate:ℝ)) (hm : Maximum P r E) :
    (next h hp).c = E.c := by
  have hn := first_order h hp hr hm (next_cal h hp) (next_prior h hp)
  funext n l
  match n with
  | 0 =>
    rw [Experiment.c_zero,Experiment.c_zero,Experiment.b,Experiment.b,next_prior,hp]
  | 1 =>
    rw [next_cal h hp,h,Experiment.b,Experiment.b,next_prior,hp]
  | i+2 =>
    have he := le_hasSum (increase_sum h hp) (i,l) (fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (weight_pos j.1).le)
        (E.c_range _ _).1) (sq_nonneg _))
    apply sub_eq_zero.mp
    by_contra hh
    have hy : 0 < increase P E (next h hp) (i,l) :=
      mul_pos (mul_pos (mul_pos (by positivity) (weight_pos _)) (c_pos h hp _ _))
        (sq_pos_of_ne_zero hh)
    exact hy.not_ge (he.trans hn)

end ThreeSat.Extremum
