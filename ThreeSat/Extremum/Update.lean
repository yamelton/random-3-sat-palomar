module
public import MeasurePort
public import ThreeSat.Extremum.Root
import all ThreeSat.Extremum.Root
@[expose] public section


/-! The variable update is a calibrated experiment with the prescribed
prior, including when its tilted density can vanish. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


variable {E : Experiment} {P : Process}
    (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack)

theorem pair_law (hp : E.prior = P.data.μ.map lack) :
    (E.law.prod E.law).map pair = P.data.law := by
  change (E.law.prod E.law).map (Prod.map liftPre liftPre) = _
  rw [← Measure.map_prod_map _ _ liftPre_m liftPre_m,law_pre hp]

theorem base_mean (hp : E.prior = P.data.μ.map lack) (k : ℕ) :
    Mean (E.law.prod E.law) (fun z => baseU z ^ k) (moment P.data.ν k) :=
  mean_pull pair_m (pair_law hp) (P.data.means_u k)

theorem mass (h : E.Calibrated) : Mean (E.law.prod E.law) bias 1 := by
  refine ((shift h 0).add (Mean.const _ 1)).congr ?_ (zero_add _)
  intro z
  rw [bias,pow_zero]
  field_simp [(z0_pos z).ne']
  ring

def law (E : Experiment) := (biased (E.law.prod E.law) bias).map output

theorem prob (h : E.Calibrated) : IsProbabilityMeasure (law E) := by
  haveI := prob_bias bias_nn (mass h)
  exact Measure.isProbabilityMeasure_map output_m.aemeasurable

theorem law_read (E : Experiment) {f : Point → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂law E) = ∫ z, bias z * f (output z) ∂E.law.prod E.law := by
  rw [law,integral_map output_m.aemeasurable hf.aestronglyMeasurable,bias_eq _ bias_m bias_nn]

theorem prior (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack) :
    (law E).map Prod.fst = P.data.ν := by
  haveI := prob h
  haveI : IsProbabilityMeasure ((law E).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  apply msg_ext
  intro k
  rw [moment,integral_map measurable_fst.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)),law_read E (by fun_prop)]
  refine ((base_mean hp k).add (shift h k)).congr
    (g := fun z => bias z * (output z).1.val ^ k) ?_ (add_zero _) |>.eq
  intro z
  change baseU z ^ k + _ = bias z * baseU z ^ k
  unfold bias
  field_simp [(z0_pos z).ne']
  ring

def update (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack) : Experiment :=
  letI := prob h
  ofPrior (law E) (prior h hp)

include h hp

theorem update_prior : (update h hp).prior = P.data.ν := prior h hp

theorem update_cal : (update h hp).Calibrated := by
  intro l
  rw [Experiment.c,Experiment.b,update_prior]
  change (∫ p, Info.mixed 1 l p ∂law E) = _
  rw [law_read E (mixed_meas _ _)]
  refine ((base_mean hp (l+1)).add (update_shift h l)).congr
    (g := fun z => bias z * Info.mixed 1 l (output z)) ?_ (add_zero _) |>.eq
  intro z
  change baseU z ^ (l+1) + _ = bias z * (y z ^ 1 * baseU z ^ l)
  rw [bias,pow_one,pow_succ]
  field_simp [(z0_pos z).ne']
  ring

theorem update_c (n l : ℕ) :
    Mean (E.law.prod E.law) (fun z => bias z * (y z ^ n * baseU z ^ l))
      ((update h hp).c n l) :=
  bias_read bias_m bias_nn output_m ((update h hp).c_mean n l)

theorem update_deficit (i l : ℕ) :
    Mean (E.law.prod E.law) (fun z =>
      (post z.1*X z.2 - Z z * y z ^ (i+2)) * (baseU z ^ l / z0 z))
      ((update h hp).deficit i l) := by
  refine ((update_c h hp 1 l).sub (update_c h hp (i+2) l)).congr ?_
  intro z
  rw [← Z_y,bias]
  ring

end ThreeSat.Extremum
