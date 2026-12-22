module
public import ThreeSat.Tree.Process
import all ThreeSat.Tree.Process
public import SPAnalysis.Update
import all SPAnalysis.Update
@[expose] public section


open MeasureTheory SurveyPropagation ThreeSat.Tree Filter Topology
noncomputable section

namespace ThreeSat.Link

theorem product_two (x : Law) : ((x : Measure Message).prod (x : Measure Message)).map strength =
    (productLaw 2 (by decide) x : Measure Message) := by
  have h := measurePreserving_finTwoArrow (x : Measure Message)
  rw [← h.map_eq,Measure.map_map strength_meas h.measurable,
    productLaw, ProbabilityMeasure.toMeasure_map]
  apply congrArg (fun f => (Measure.pi (fun _ : Fin 2 => (x : Measure Message))).map f)
  ext v
  exact (Fin.prod_univ_two (fun i => (v i:ℝ))).symm

end ThreeSat.Link
