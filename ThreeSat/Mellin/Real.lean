module
public import ThreeSat.Mellin.Tangent
import all ThreeSat.Mellin.Tangent
@[expose] public section


/-! The real part is a scaled isometry on differences of calibrated
observations with the same prior. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def linear (E : Experiment) (z : Node) := (osc E z.1 z.2).re
def norm2 (E D : Experiment) := ∑' m, Info.weight m.1 * step E D m ^ 2

theorem scalar_cross (u v : ℂ) : (u*conj v).re + (u*v).re = 2*u.re*v.re := by
  simp [Complex.mul_re]; ring

theorem Frame.real_cross (F : Frame) (E D : Experiment) :
    Mean F.law (fun z => 2*linear E z*linear D z) (bilinear E D) := by
  have hi := F.unconjugated E D
  have he : (∫ z, osc E z.1 z.2 * osc D z.1 z.2 ∂F.law) = 0 := by
    rw [Frame.law,integral_prod_symm _ hi]
    simp only [fun t => (F.prod_cancel E D t).2]
    simp
  have hz : Mean F.law (fun z => (osc E z.1 z.2*osc D z.1 z.2).re) 0 :=
    ⟨hi.re,(integral_re hi).trans (congrArg Complex.re he)⟩
  exact ((F.cross E D).add hz).congr (fun z => scalar_cross _ _) (add_zero _)

variable {E D : Experiment}

theorem norm_sum (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    HasSum (fun m => Info.weight m.1 * step E D m ^ 2)
      (bilinear E E - bilinear E D - bilinear D E + bilinear D D) := by
  refine ((((bilinear_sum E E).sub (bilinear_sum E D)).sub (bilinear_sum D E)).add
    (bilinear_sum D D)).congr_fun fun m => ?_
  simp only [Experiment.remaining,Experiment.deficit,h m.2,d m.2,Experiment.b,hp,step]
  ring

theorem real_isometry (F : Frame) (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = D.prior) :
    Mean F.law (fun z => 2*(linear E z - linear D z)^2) (norm2 E D) := by
  rw [norm2,(norm_sum h d hp).tsum_eq]
  exact ((((F.real_cross E E).sub (F.real_cross E D)).sub (F.real_cross D E)).add
    (F.real_cross D D)).congr fun z => by ring

theorem level_step (r : ℝ≥0) (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = D.prior) (z : Node) :
    level E r z.1 z.2-level D r z.1 z.2 =
      2*(r:ℝ)*(linear E z-linear D z) := by
  simp only [level,linear,osc,unit_eq h d hp,Complex.sub_re]
  ring

end ThreeSat.Mellin

