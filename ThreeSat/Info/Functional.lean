module
public import ThreeSat.Info.Calibration
import all ThreeSat.Info.Calibration
@[expose] public section


/-!
The precise real-valued information functional. Each experiment stores
the failure probability, so that one minus its value is the normalizer.
The two signs are independent Poisson products.
-/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
open scoped NNReal
noncomputable section

namespace ThreeSat.Info

def fieldCost (p : Pair) := -log (Stability.norm p.1 p.2)
def firstCost (P : Process) := ∫ p, fieldCost p ∂P.data.law
def secondCost (P : Process) := ∑' j : ℕ, (moment P.data.ν (j+1))^3/(j+1:ℝ)
def Balanced (P : Process) (r : ℝ) : Prop := firstCost P = 2*r*secondCost P

def iterateMoments (rate : ℝ) (z : Array2) := flip (poissonFlip rate (fun n l => z n l^2))

namespace Experiment

variable (E : Experiment)

def field (r : ℝ≥0) := E.warning.sign r
def site (r : ℝ≥0) := (E.field r).product (E.field r)
def value (rate : ℝ≥0) (r : ℝ) := (E.site rate).gain - 2*r*E.clause.gain
def difference (rate : ℝ≥0) (r : ℝ) := 2*r*E.clause.loss - (E.site rate).loss

theorem field_c (r : ℝ≥0) (n l : ℕ) :
    (E.field r).c n l = iterateMoments r E.c n l := by
  rw [field,sign_c,iterateMoments,show E.warning.c = fun n l => E.c n l ^ 2 by
    funext n l; exact E.warning_c n l]

theorem site_c (r : ℝ≥0) (n l : ℕ) :
    (E.site r).c n l = (iterateMoments r E.c n l)^2 := by
  rw [site,product_c,field_c,sq]

theorem Calibrated.site {E : Experiment} (h : E.Calibrated) (r : ℝ≥0) :
    (E.site r).Calibrated :=
  ((h.power 1).sign r).mul ((h.power 1).sign r)

theorem base_log : HasSum (fun j : ℕ => E.b (j+1)/(j+1:ℝ)) E.base := by
  refine positive_sum (f := fun (j : ℕ) p => x p^(j+1)/(j+1:ℝ))
    (fun j => (E.b_mean (j+1)).div _) (fun j p => div_nonneg
      (pow_nonneg (xr p).1 _) (by positivity)) E.base_mean.integrable ?_
  intro p
  exact Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg (xr p).1).trans_lt (xr p).2)

variable {E} {P : Process}

theorem field_prior (hp : E.prior = P.data.ν) : (E.field P.rate).prior = P.data.μ.map lack := by
  rw [field,sign_prior,warning_prior,hp,P.signs]

theorem site_prior (hp : E.prior = P.data.ν) :
    (E.site P.rate).prior = P.data.law.map (fun p => strength (lack p.1,lack p.2)) := by
  rw [site,product_prior,field_prior hp,Measure.map_prod_map _ _ lack_meas lack_meas,
    Measure.map_map strength_meas (lack_meas.prodMap lack_meas)]
  rfl

theorem site_base (hp : E.prior = P.data.ν) : (E.site P.rate).base = firstCost P := by
  let f : Msg → ℝ := fun t => -log (1-t.val)
  have hf : Measurable f := by unfold f; fun_prop
  have he (p : Pair) : f (strength (lack p.1,lack p.2)) = fieldCost p := by
    change -log (1-(1-p.1.val)*(1-p.2.val)) = -log (Stability.norm p.1 p.2)
    unfold Stability.norm
    congr 2
    ring
  change (∫ p, f p.1 ∂(E.site P.rate).law) = _
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    show (E.site P.rate).law.map Prod.fst = _ from site_prior hp,
    integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable]
  simp_rw [he]
  rfl

theorem clause_base (hp : E.prior = P.data.ν) : E.clause.base = secondCost P := by
  have he := E.clause.base_log
  simp_rw [clause_b,b,hp] at he
  exact he.tsum_eq.symm

theorem cancellation {r : ℝ} (hb : Balanced P r) (hp : E.prior = P.data.ν) :
    E.value P.rate r = E.difference P.rate r := by
  rw [value,gain_eq,gain_eq,site_base hp,clause_base hp,difference]
  rw [show firstCost P = 2*r*secondCost P from hb]
  ring

end Experiment

/-- The information condition of the manuscript for arbitrary random refinements. -/
def Information (P : Process) (r : ℝ) : Prop :=
  ∀ E : Experiment, E.prior = P.data.ν → E.Martingale → E.value P.rate r ≤ 0

def Comparison (P : Process) (r : ℝ) : Prop :=
  ∀ E : Experiment, E.prior = P.data.ν → E.Calibrated →
    2*r*E.clause.loss ≤ (E.site P.rate).loss

theorem Comparison.information {P : Process} {r : ℝ} (h : Comparison P r) (hb : Balanced P r) :
    Information P r := by
  intro E hp hm
  rw [Experiment.cancellation hb hp,Experiment.difference]
  exact sub_nonpos.mpr (h E hp (E.martingale_calibrated hm))

end ThreeSat.Info
