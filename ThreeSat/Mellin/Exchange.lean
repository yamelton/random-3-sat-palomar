module
public import ThreeSat.Mellin.Gram
import all ThreeSat.Mellin.Gram
public import ThreeSat.Mellin.Field
import all ThreeSat.Mellin.Field
@[expose] public section


/-! Interchange of averaging over observations and the two spectral
integrals. The diagonal bounds use only the inverse moment of the prior. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


variable {S : Type} [MeasurableSpace S] {μ : Measure S}

def Small (μ : Measure S) (f : S → Point → ℂ) : Prop :=
  Measurable (Function.uncurry f) ∧
  ∀ p : Point, Integrable (fun z => ‖f z p‖^2) μ ∧ (∫ z, ‖f z p‖^2 ∂μ) ≤ xGap p

theorem Small.conjugate {f : S → Point → ℂ} (h : Small μ f) :
    Small μ (fun z p => conj (f z p)) := by
  refine ⟨Complex.continuous_conj.measurable.comp h.1,fun p => ?_⟩
  simpa only [Complex.norm_conj] using h.2 p

theorem Small.cross {f g : S → Point → ℂ} (hf : Small μ f) (hg : Small μ g) (p q : Point) :
    Integrable (fun z => f z p * g z q) μ ∧
      (∫ z, ‖f z p * g z q‖ ∂μ) ≤ xGap p+xGap q := by
  have ha := hf.2 p
  have hb := hg.2 q
  have hn := ha.1.add hb.1
  have he (z : S) : ‖f z p * g z q‖ ≤ ‖f z p‖^2+‖g z q‖^2 := by
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖f z p‖-‖g z q‖),sq_nonneg (‖f z p‖),sq_nonneg (‖g z q‖)]
  have hm : Measurable (fun z => f z p * g z q) :=
    (hf.1.comp (show Measurable (fun z : S => (z,p)) by fun_prop)).mul
      (hg.1.comp (show Measurable (fun z : S => (z,q)) by fun_prop))
  have hi := hn.mono' hm.aestronglyMeasurable (ae_of_all _ he)
  exact ⟨hi,(integral_mono hi.norm hn he).trans
    ((integral_add ha.1 hb.1).le.trans (add_le_add ha.2 hb.2))⟩

theorem exchange [SFinite μ] (E D : Experiment) {f g : S → Point → ℂ} (hf : Small μ f) (hg : Small μ g) :
    Integrable (fun z => (∫ p, f z p ∂E.law)*(∫ q, g z q ∂D.law)) μ ∧
    (∫ z, (∫ p, f z p ∂E.law)*(∫ q, g z q ∂D.law) ∂μ) =
      ∫ u, (∫ z, f z u.1*g z u.2 ∂μ) ∂E.law.prod D.law := by
  let h (z : S) (u : Duo) := f z u.1 * g z u.2
  have hm : Measurable (Function.uncurry h) :=
    (hf.1.comp (show Measurable (fun z : S × Duo => (z.1,z.2.1)) by fun_prop)).mul
      (hg.1.comp (show Measurable (fun z : S × Duo => (z.1,z.2.2)) by fun_prop))
  have hi : Integrable (Function.uncurry h) (μ.prod (E.law.prod D.law)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun u => (hf.cross hg u.1 u.2).1,?_⟩
    refine ((E.finite.comp_fst D.law).add (D.finite.comp_snd E.law)).mono'
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ ?_)
    intro u
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hf.cross hg u.1 u.2).2
  have he (z : S) :
      (∫ u, h z u ∂E.law.prod D.law) = (∫ p, f z p ∂E.law)*(∫ q, g z q ∂D.law) :=
    integral_prod_mul (f z) (g z)
  simp_rw [← he]
  exact ⟨hi.integral_prod_left,integral_integral_swap hi⟩

theorem abs_square {f : S → ℂ} {a : ℝ} (hi : Integrable (fun z => f z * conj (f z)) μ)
    (he : (∫ z, f z * conj (f z) ∂μ) = (a:ℂ)) :
    Mean μ (fun z => ‖f z‖ ^ 2) a := by
  have hx (z : S) : (f z * conj (f z)).re = ‖f z‖ ^ 2 := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hw := (integral_re hi).trans (congrArg Complex.re he)
  exact (show Mean μ (fun z => (f z*conj (f z)).re) a from ⟨hi.re,hw⟩).congr hx

end ThreeSat.Mellin
