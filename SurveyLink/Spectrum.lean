module
public import SPAnalysis.FeatureSpace
import all SPAnalysis.FeatureSpace
public import SPAnalysis.ZeroKernel
import all SPAnalysis.ZeroKernel
public import ThreeSat.Spectrum.Frame
import all ThreeSat.Spectrum.Frame
public import ThreeSat.Mellin.Real
import all ThreeSat.Mellin.Real
@[expose] public section


/-! The Fourier identities are supplied by the checked analysis of
Achlioptas and Vorobyev. All transforms on refined observations and
the reconstruction of the information functional are proved here. -/
open MeasureTheory SurveyPropagation.Fourier
open scoped NNReal
noncomputable section

namespace ThreeSat.Link

def densities : Spectrum.Densities where
  ρ := density
  pos := density_nonneg
  even := density_even
  meas := density_meas
  integ n := by simpa using weighted_density_integrable (n+1) 0 (Nat.succ_pos n)
  invert := positive_density_reconstruction
  singular y := ⟨zero_density_integrable y,zero_density_reconstruction y⟩

def spectrum := Spectrum.frame densities

theorem information {E : Info.Experiment} {P : Tree.Process} {a : ℝ}
    (h : E.Calibrated) (hp : E.prior = P.data.ν) (hr : (P.rate:ℝ) = 3*a/2) :
    E.difference P.rate a = (∫ z, Mellin.charge E.warning P.rate z ∂spectrum.law) -
      2*(P.rate:ℝ)*E.cost :=
  Mellin.information spectrum h hp hr

theorem blind_tangent {E : Info.Experiment} {P : Tree.Process} {a : ℝ}
    (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*a/2) (hb : Info.Balanced P a) :
    E.difference P.rate a =
      (∫ z, Mellin.liftAt E.warning (Blind.diag E).warning P.rate z ∂spectrum.law) -
        2*(P.rate:ℝ)*Mellin.totalCost E (Blind.diag E) :=
  Mellin.blind_tangent spectrum h hp hr hb

end ThreeSat.Link
