module
public import Unified.InversionProofCorrelation
import all Unified.InversionProofCorrelation
@[expose] public section


/-! The fundamental frequency law has characteristic function
exp(x/2)/(1+exp x), and mass 1/2. Frequencies use the paper's normalization. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def signal (t : ℝ) : ℂ := ↑(phi t)

theorem signal_corr : signal = corr (fun x => ↑(pulse x)) := (funext pulse_corr).symm

theorem signal_cont : Continuous signal := by
  unfold signal phi
  exact Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop)
    (fun t => ne_of_gt (by positivity)))

theorem signal_int : Integrable signal := by
  rw [signal_corr]
  exact corr_int pulse_int.ofReal

theorem signal_nn (w : ℝ) : 𝓕 signal w = ↑‖𝓕 signal w‖ := by
  rw [signal_corr]
  exact corr_nonneg pulse_int.ofReal w

theorem density_int : Integrable (𝓕 signal) :=
  ft_integrable signal_int signal_cont.continuousAt signal_nn

def freqDensity (t : ℝ) := ENNReal.ofReal ‖𝓕 signal t‖
def seed0 : Measure ℝ := volume.withDensity freqDensity
def seed : Measure ℝ := seed0.map (fun x => (2 * π) * x)

instance : IsFiniteMeasure seed0 := by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_norm _).mp density_int.2).ne

instance : IsFiniteMeasure seed := by unfold seed; infer_instance

instance : NoAtoms seed := by
  constructor
  intro x
  rw [seed,Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  apply withDensity_absolutelyContinuous
  have he : (fun y : ℝ => (2*π)*y) ⁻¹' {x} = {x / (2*π)} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    rw [eq_div_iff (by positivity),mul_comm]
  rw [he,measure_singleton]

theorem seed_char (x : ℝ) : charFun seed x = signal x := by
  rw [seed,charFun_map_mul,charFun_apply_real,seed0]
  have hm : Measurable freqDensity := (ft_continuous signal_int).norm.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← signal_int.fourier_inversion density_int (signal_cont.continuousAt (x:=x)),
    Real.fourierIntegralInv_eq_fourierIntegral_neg,
    Real.fourierIntegral_real_eq_integral_exp_smul]
  congr with t
  rw [freqDensity,ENNReal.toReal_ofReal (norm_nonneg _),Complex.real_smul,smul_eq_mul,
    mul_comm,← signal_nn]
  push_cast
  ring_nf

theorem seed_mass : seed.real univ = 1/2 := by
  have h := seed_char 0
  rw [charFun_zero] at h
  apply Complex.ofReal_injective
  simpa [signal,phi,one_add_one_eq_two] using h

end Stationarity.PoissonMix.Inversion
