module
public import Unified.InversionProofSeed
import all Unified.InversionProofSeed
@[expose] public section

/-! The n-th probability kernel power uses n+1 copies of the seed,
without normalizing the mass. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def freq : ℕ → Measure ℝ
  | 0 => seed
  | n+1 => ((freq n).prod seed).map (fun p => p.1 + p.2)

instance freq_finite (n : ℕ) : IsFiniteMeasure (freq n) := by
  induction n with
  | zero => exact (inferInstance : IsFiniteMeasure seed)
  | succ n ih =>
    rw [freq]
    infer_instance

instance freq_atomless (n : ℕ) : NullSingletonClass (freq n) := by
  cases n with
  | zero => exact (inferInstance : NullSingletonClass seed)
  | succ n =>
    constructor
    intro x
    have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
    rw [freq,Measure.map_apply hm (measurableSet_singleton x),
      Measure.prod_apply (hm (measurableSet_singleton x))]
    have e (u : ℝ) :
        Prod.mk u ⁻¹' ((fun z : ℝ × ℝ => z.1+z.2) ⁻¹' {x}) = {x-u} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_sub_iff_add_eq,add_comm]
    simp_rw [e,measure_singleton,lintegral_zero]

theorem freq_char (n : ℕ) (x : ℝ) : charFun (freq n) x = (phi x:ℂ)^(n+1) := by
  induction n with
  | zero => simpa [freq,signal] using seed_char x
  | succ n ih =>
    have H (μ : Measure ℝ) [IsFiniteMeasure μ] :
        charFun ((μ.prod seed).map (fun p => p.1+p.2)) x =
          charFun μ x * charFun seed x := by
      rw [charFun_apply_real,integral_map (by fun_prop) (by apply Continuous.aestronglyMeasurable; fun_prop),
        charFun_apply_real,charFun_apply_real,← integral_prod_mul]
      congr with z
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [freq,H,ih,seed_char,signal,pow_succ _ (n+1)]

theorem freq_mass (n : ℕ) : (freq n).real univ = (1/2:ℝ)^(n+1) := by
  have h := freq_char n 0
  rw [charFun_zero] at h
  apply Complex.ofReal_injective
  simpa [phi,one_add_one_eq_two] using h

end Stationarity.PoissonMix.Inversion
