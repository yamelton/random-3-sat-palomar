module
public import ThreeSat.Blind.Insert
import all ThreeSat.Blind.Insert
@[expose] public section


/-! A telescoping formula for two independent signs. Both summands use
the same background. All changes of measure are finite. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def payout (b : Bool) (t p : ℝ) (E D : Experiment) :=
  ∫ z, pay b t p z ∂E.law.prod D.law

variable {E D Ω : Experiment} {r : ℝ≥0} {t p : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)
include ht hp

theorem payout_avg (b : Bool) (A E D : Experiment) :
    payout b t p A (half E D) = (payout b t p A E+payout b t p A D)/2 := by
  rw [payout,payout,payout,integral_prod_symm _ (pay_int ht hp _ _ _),
    integral_prod_symm _ (pay_int ht hp _ _ _),integral_prod_symm _ (pay_int ht hp _ _ _)]
  exact half_int (pay_int ht hp b A E).integral_prod_right (pay_int ht hp b A D).integral_prod_right

theorem payout_swap (E D : Experiment) : payout true t p E D = payout false t p D E :=
  (Mean.of_int (pay_int ht hp false D E)).swap.eq

theorem payout_diff (E D : Experiment) :
    payout false t p D D - payout false t p E E =
      payout false t p D (half E D)-payout false t p E (half E D) +
      (payout true t p D (half E D)-payout true t p E (half E D)) := by
  simp_rw [payout_avg ht hp,payout_swap ht hp]
  ring

theorem merge_mean (b : Bool) (Ω A E : Experiment) (f : Point → Point) (hf : Measurable f)
    (D : Experiment) (hd : E.law.map f = D.law) :
    Mean ((Ω.law.prod A.law).prod E.law) (fun u => pay b t p (append u.1 (f u.2)))
      (payout b t p (merge Ω D) A) := by
  have ha := measurePreserving_prodAssoc Ω.law A.law E.law
  have hb : MeasurePreserving (Prod.map id Prod.swap) (Ω.law.prod (A.law.prod E.law))
      (Ω.law.prod (E.law.prod A.law)) :=
    (MeasurePreserving.id Ω.law).prod Measure.measurePreserving_swap
  have hc := (measurePreserving_prodAssoc Ω.law E.law A.law).symm
  have he : MeasurePreserving (Prod.map id f) (Ω.law.prod E.law) (Ω.law.prod D.law) :=
    (MeasurePreserving.id Ω.law).prod ⟨hf,hd⟩
  have hj : MeasurePreserving join (Ω.law.prod D.law) (merge Ω D).law := ⟨join_m,rfl⟩
  have hw := ((hj.comp he).prod (MeasurePreserving.id A.law)).comp (hc.comp (hb.comp ha))
  exact mean_pull hw.measurable hw.map_eq (Mean.of_int (pay_int ht hp _ _ _))

theorem transfer_mean (b : Bool) (Ω A : Experiment) (h : E.Calibrated) :
    Mean (Ω.law.prod A.law) (transfer (incTest E) b t p)
      (payout b t p (merge Ω E) A - payout b t p (merge Ω (diag E)) A) := by
  have hu := (merge_mean ht hp b Ω A E id measurable_id E Measure.map_id).sub
    (merge_mean ht hp b Ω A E reset reset_m (diag E) rfl)
  have he := hu.integrable.integral_prod_left
  have hh := (integral_prod _ hu.integrable).symm.trans hu.eq
  exact (show Mean _ _ _ from ⟨he,hh⟩).congr
    fun z => (insert_mean ht hp b z h).eq

theorem trace_mean (b : Bool) (A : Experiment) (h : E.Calibrated)
    (hs : Trace (diag E) E Ω r) :
    Mean (Ω.law.prod A.law) (fun z => (r:ℝ)*transfer (incTest E) b t p z)
      (payout b t p (E.sign r) A - payout b t p ((diag E).sign r) A) := by
  have he := hs.integral (g := fun w => ∫ q, pay b t p (w,q) ∂A.law)
    (pay_int ht hp _ _ _).integral_prod_left (pay_int ht hp _ _ _).integral_prod_left
    (pay_int ht hp _ _ _).integral_prod_left (pay_int ht hp _ _ _).integral_prod_left
  refine ((transfer_mean ht hp b Ω A h).scale (r:ℝ)).congr (fun _ => rfl) ?_
  simp only [payout,integral_prod _ (pay_int ht hp _ _ _)]
  exact he.symm

def sideAvg (E : Experiment) (r : ℝ≥0) := half ((diag E).sign r) (E.sign r)
def both (F : ℝ → ℝ → ℝ) (t p : ℝ) (z : Duo) :=
  transfer F false t p z + transfer F true t p z

theorem both_mean (h : E.Calibrated) (hs : Trace (diag E) E Ω r) :
    Mean (Ω.law.prod (sideAvg E r).law) (fun z => (r:ℝ)*both (incTest E) t p z)
      (payout false t p (E.sign r) (E.sign r) -
        payout false t p ((diag E).sign r) ((diag E).sign r)) := by
  rw [payout_diff ht hp]
  exact ((trace_mean ht hp false _ h hs).add (trace_mean ht hp true _ h hs)).congr
    (fun z => (mul_add _ _ _).symm)

end ThreeSat.Blind

