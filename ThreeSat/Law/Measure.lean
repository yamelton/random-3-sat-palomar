module
public import ThreeSat.Law.Atoms
import all ThreeSat.Law.Atoms
public import ThreeSat.Mean
import all ThreeSat.Mean
@[expose] public section


/-! The canonical Borel probability associated to a finite law. -/
open MeasureTheory Finset
open scoped ENNReal
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Law Ω)

def measure : Measure Ω :=
  ∑ x ∈ P.support, ENNReal.ofReal (P.atom x) • Measure.dirac x

theorem measure_mean (f : Ω → ℝ) : Mean P.measure f (P.E f) := by
  have he (x : Ω) (_ : x ∈ P.support) :
      Integrable f (ENNReal.ofReal (P.atom x) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold measure
  refine ⟨integrable_finset_sum_measure.mpr he,?_⟩
  rw [integral_finset_sum_measure he,P.E_eq]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (P.atom_nn _),
    smul_eq_mul]

instance measure_prob : IsProbabilityMeasure P.measure := by
  have ht := (P.measure_mean (fun _ => 1)).eq
  rw [integral_const,smul_eq_mul,mul_one,P.E_const,Measure.real] at ht
  have hh : P.measure Set.univ ≠ ⊤ := by intro e; rw [e,ENNReal.toReal_top] at ht; exact zero_ne_one ht
  exact ⟨by rw [← ENNReal.ofReal_toReal hh,ht,ENNReal.ofReal_one]⟩

def probability : ProbabilityMeasure Ω := ⟨P.measure,inferInstance⟩

@[simp] theorem integral_E (f : Ω → ℝ) : ∫ x, f x ∂P.measure = P.E f :=
  (P.measure_mean f).eq

end ThreeSat.Discrete.Law
