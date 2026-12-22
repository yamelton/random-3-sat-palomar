module
public import ThreeSat.Mellin.Turn
import all ThreeSat.Mellin.Turn
public import ThreeSat.Mellin.Adjoint
import all ThreeSat.Mellin.Adjoint
@[expose] public section


/-! A formula at every stationary refinement. The cost is a nonnegative
series of weighted squares and the reward an exponential remainder. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def fare (E D : Experiment) (m : Index) :=
  Info.weight m.1 * price (D.c (m.1+2) m.2) (E.c (m.1+2) m.2)
def totalCost (E D : Experiment) := ∑' m, fare E D m

theorem fare_nn (E D : Experiment) (m : Index) : 0 ≤ fare E D m :=
  mul_nonneg (Info.weight_pos _).le (div_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (D.c_range _ _).1 (mul_nonneg (by norm_num) (E.c_range _ _).1))) (by norm_num))

variable {E D : Experiment} {P : Process} {a : ℝ}

theorem fare_eq (d : D.Calibrated) (hp : E.prior = D.prior) (m : Index) :
    E.bill m - D.bill m + D.remaining m * step E.warning D.warning m = fare E D m := by
  simp only [Experiment.bill,Experiment.remaining,step,Experiment.warning_c,d m.2,
    fare,Experiment.b,hp,price]
  ring

theorem fare_total (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    HasSum (fare E D) (totalCost E D) := by
  unfold totalCost
  refine Summable.hasSum ((((Experiment.bill_sum h).summable.sub
    (Experiment.bill_sum d).summable).add (rem_summable D (step_bound E.warning D.warning))).congr ?_)
  exact fun m => fare_eq d hp m

theorem tangent (F : Frame) (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = P.data.ν) (hd : D.prior = P.data.ν) (hr : (P.rate:ℝ) = 3*a/2)
    (hf : Extremum.next d hd = D) :
    Mean F.law (liftAt E.warning D.warning P.rate)
      (E.difference P.rate a - D.difference P.rate a + 2*(P.rate:ℝ)*totalCost E D) := by
  have hw : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp,hd]
  have hi := turn_mean F P.rate (unit_eq (h.power 1) (d.power 1) hw)
  have hc := diff_term ((d.power 1).sign _) (Experiment.field_prior hd) (h.power 1) (d.power 1) hw
  unfold Extremum.next at hf
  rw [hf] at hc
  have he := hp.trans hd.symm
  have hx := ((Experiment.bill_sum h).sub (Experiment.bill_sum d)).add hc
  have hs := hx.unique ((fare_total h d he).congr_fun (fun m => fare_eq d he m))
  refine hi.congr (fun _ => rfl) ?_
  rw [Experiment.identity h hp hr,Experiment.identity d hd hr,← hs,Experiment.field,Experiment.field]
  unfold Experiment.warning
  ring

theorem update_congr {A B : Experiment} {g : A.Calibrated} {k : B.Calibrated}
    {pa : A.prior = P.data.μ.map lack} {pb : B.prior = P.data.μ.map lack}
    (he : A = B) : update g pa = update k pb := by subst B; rfl

theorem diagonal_fixed (hp : E.prior = P.data.ν) :
    Extremum.next (diag_cal E) ((diag_prior E).trans hp) = diag E := by
  refine Eq.trans (update_congr ?_) (update_diag hp)
  change ((diag E).warning.sign _) = _
  rw [diag_warning]

theorem blind_tangent (F : Frame) (h : E.Calibrated)
    (hp : E.prior = P.data.ν) (hr : (P.rate:ℝ) = 3*a/2) (hb : Balanced P a) :
    E.difference P.rate a = (∫ z, liftAt E.warning (diag E).warning P.rate z ∂F.law) -
      2*(P.rate:ℝ)*totalCost E (diag E) := by
  have hd := (diag_prior E).trans hp
  have hh := tangent F h (diag_cal _) hp hd hr (diagonal_fixed hp)
  rw [hh.eq,← Experiment.cancellation hb hd,(diag_blind E).equality (diag_cal _) _ _]
  ring

end ThreeSat.Mellin
