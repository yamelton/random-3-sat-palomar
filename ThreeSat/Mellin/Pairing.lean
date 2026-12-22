module
public import ThreeSat.Mellin.Transform
import all ThreeSat.Mellin.Transform
public import ThreeSat.Extremum.Adjoint
import all ThreeSat.Extremum.Adjoint
@[expose] public section


/-! Polarization of the isometry, retaining the orientation of the
two refinements for the adjoint calculation. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def bilinear (E D : Experiment) := ∫ z, pair z.1 z.2 ∂E.law.prod D.law

theorem bilinear_sum (E D : Experiment) :
    HasSum (fun m => D.remaining m * E.deficit m.1 m.2) (bilinear E D) := by
  have hx (A : Experiment) (m : Index) : Mean A.law (fun p => (X p-X p^(m.1+2))*x p^m.2)
      (A.deficit m.1 m.2) :=
    ((A.c_mean 1 m.2).sub (A.c_mean (m.1+2) m.2)).congr (fun _ => by simp [Info.mixed,sub_mul])
  have hs := positive_sum (fun m => ((hx E m).prod (hx D m)).scale (Info.weight m.1))
    (fun m z => mul_nonneg (Info.weight_pos _).le (mul_nonneg
      (mul_nonneg (row_mem (Xr _) _).1 (pow_nonneg (xr _).1 _))
      (mul_nonneg (row_mem (Xr _) _).1 (pow_nonneg (xr _).1 _))))
    (pair_int E D) (fun z => (pair_sum z.1 z.2).congr_fun fun _ => (mul_assoc _ _ _).symm)
  exact hs.congr_fun fun m => by unfold Experiment.remaining Experiment.deficit; ring

theorem Frame.cross (F : Frame) (E D : Experiment) :
    Mean F.law (fun z => (osc E z.1 z.2 * conj (osc D z.1 z.2)).re) (bilinear E D) := by
  have he := exchange E D F.small F.small.conjugate
  simp_rw [osc_eq,← integral_conj]
  refine ⟨he.1.re, (integral_re he.1).trans (congrArg (β:=ℝ) (a₂:=(bilinear E D:ℂ)) Complex.re ?_)⟩
  refine he.2.trans ?_
  simp_rw [F.signal_prod]
  rw [integral_complex_ofReal]; rfl

theorem Frame.unconjugated (F : Frame) (E D : Experiment) :
    Integrable (fun z => osc E z.1 z.2 * osc D z.1 z.2) F.law := by
  simp_rw [osc_eq]
  exact (exchange E D F.small F.small).1

theorem Frame.flat (F : Frame) (E D G : Experiment) :
    Mean F.law (fun z => (osc E z.1 z.2 * osc D z.1 z.2 * conj (out G unit z.2)).re) 0 := by
  let f (z : Node) := osc E z.1 z.2 * osc D z.1 z.2 * conj (out G unit z.2)
  have ho := (out_m G).comp (show Measurable (fun z : Node => (unit,z.2)) from
    measurable_const.prodMk measurable_snd)
  have hm : Measurable f :=
    ((osc_m E).mul (osc_m D)).mul (Complex.continuous_conj.measurable.comp ho)
  have hi : Integrable f F.law := by
    refine ((F.unconjugated E D).norm.mul_const (∫ p, xGap p ∂G.law)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    dsimp only [f]
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (out_bound G _ _) (norm_nonneg _)
  have he : (∫ z, f z ∂F.law) = 0 := by
    rw [Frame.law,integral_prod_symm _ hi]
    have hx (t : Rear) : (∫ s, f (s,t) ∂F.σ) = 0 := by
      simp only [f]
      rw [integral_mul_const,(F.prod_cancel E D t).2,zero_mul]
    simp_rw [hx]
    simp
  exact ⟨hi.re,(integral_re hi).trans (congrArg Complex.re he)⟩

end ThreeSat.Mellin
