module
public import ThreeSat.Polarized.Phase
import all ThreeSat.Polarized.Phase
@[expose] public section


/-! Interchange of averaging over the two independent fields and
integration with respect to the spectral measure. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


variable (F : Frame) (E : Experiment)

def raw (E : Experiment) (z : Node) := 2*linear E z * linear E z
def mixed (E : Experiment) (p : Pair) (z : Node) := (phase p z.2).re * raw E z

theorem phase_square (p : Pair) :
    Mean F.law (fun z => (phase p z.2).re*‖osc E z.1 z.2‖^2) (full (U p) (W p) E) := by
  have he := exchange E E (shrink_small F p.1) (shrink_small F p.2).conjugate
  simp_rw [shrink_prod] at he
  rw [integral_complex_ofReal] at he
  refine (show Mean F.law _ (full (U p) (W p) E) from
    ⟨he.1.re,(integral_re he.1).trans (congrArg Complex.re he.2)⟩).congr ?_
  intro z
  have hw (a : Factor) :
      (∫ v, shrink a z v ∂E.law) = lift a z.2 * osc E z.1 z.2 := by
    rw [osc_eq,← integral_const_mul]; rfl
  rw [integral_conj,hw,hw,map_mul (starRingEnd ℂ),mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change (phase p z.2 * (↑(‖osc E z.1 z.2‖^2):ℂ)).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem phase_flat (p : Pair) :
    Mean F.law (fun z => (phase p z.2).re*(osc E z.1 z.2*osc E z.1 z.2).re) 0 := by
  let f (z : Node) := (phase p z.2).re*(osc E z.1 z.2*osc E z.1 z.2).re
  have hm : Measurable f :=
    (phase_m.comp (show Measurable (fun z : Node => (p,z.2)) by fun_prop)).mul
      (Complex.measurable_re.comp ((osc_m E).mul (osc_m E)))
  have hi : Integrable f F.law := by
    refine (F.unconjugated E E).re.norm.mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
    exact fun z => by
      unfold f
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (phase_le _ _)
  refine ⟨hi,?_⟩
  rw [Frame.law,integral_prod_symm f hi]
  have hw (t : Rear) : (∫ s, f (s,t) ∂F.σ) = 0 := by
    simp only [f]
    have hf := (integral_re (F.prod_cancel E E t).1).trans (congrArg Complex.re (F.prod_cancel E E t).2)
    rw [integral_const_mul]
    exact (congrArg (fun x => (phase p t).re * x) hf).trans (mul_zero _)
  simp_rw [hw]; simp

theorem mixed_mean (p : Pair) :
    Mean F.law (mixed E p) (full (U p) (W p) E) := by
  refine ((phase_square F E p).add (phase_flat F E p)).congr (fun z => ?_) (add_zero _)
  rw [← mul_add,mixed,raw,linear,← scalar_cross,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

variable {μ : Measure Pair} [IsProbabilityMeasure μ] {a : Rear → ℝ}

theorem averaged (h : ∀ t, Mean μ (fun p => (phase p t).re) (a t)) :
    Mean F.law (fun z => a z.2 * raw E z) (∫ p, full (U p) (W p) E ∂μ) := by
  have hi : Integrable (Function.uncurry (mixed E)) (μ.prod F.law) := by
    have hm : Measurable (Function.uncurry (mixed E)) := by
      have hh : Measurable (linear E) := Complex.measurable_re.comp (osc_m E)
      exact (phase_m.comp (show Measurable (fun z : Pair × Node => (z.1,z.2.2)) by fun_prop)).mul
        (((hh.comp measurable_snd).const_mul _).mul (hh.comp measurable_snd))
    refine ((F.real_cross E E).integrable.norm.comp_snd μ).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Function.uncurry,mixed,norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (phase_le _ _)
  have he : Mean F.law (fun z => ∫ p, mixed E p z ∂μ)
      (∫ p, full (U p) (W p) E ∂μ) := by
    refine ⟨hi.integral_prod_right,?_⟩
    rw [← integral_integral_swap hi]
    simp_rw [(mixed_mean F E _).eq]
  exact he.congr fun z => ((h z.2).mul _).eq

end ThreeSat.Polarized
