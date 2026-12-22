module
public import ThreeSat.Midpoint.Weights
import all ThreeSat.Midpoint.Weights
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Midpoint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights


open ThreeSat.Mesh


theorem flip_front (p : Key) :
    (rowS 14 (reflect p)).val = conj (rowS 14 p).val := by
  apply Complex.ext <;> simp [rowS,Spectrum.root,Spectrum.node,flip_freq] <;> rfl

theorem flip_rear (p : Key) :
    (rowT 14 (reflect p)).val = conj (rowT 14 p).val := by
  apply Complex.ext <;> simp [rowT,Spectrum.tail,Spectrum.node,flip_freq] <;> rfl

theorem flip_wave {x : ℝ} (hx : 0 < x) (z : ℂ) :
    wave (conj z) x = conj (wave z x) := by
  rw [wave_exp hx,wave_exp hx,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

theorem flip_character (p q : Key) (x : Point) :
    character (rowS 14 (reflect p)) (rowT 14 (reflect q)) x =
      conj (character (rowS 14 p) (rowT 14 q) x) := by
  rw [character,character,map_mul,flip_rear,flip_wave (pre_ok x).1]
  rcases (post_ok x).1.eq_or_lt with h|h
  · rw [← h,wave_zero,wave_zero,map_zero]
  rw [flip_front,flip_wave h]

theorem flip_level (p q : Key) (E : Experiment) (r : ℝ≥0) :
    level E r (rowS 14 (reflect p)) (rowT 14 (reflect q)) =
    level E r (rowS 14 p) (rowT 14 q) := by
  unfold level out
  rw [funext (flip_character p q),integral_conj,Complex.conj_re]

theorem flip_gap (E D : Experiment) (r : ℝ≥0) (p q : Key) :
    liftAt E D r (rowS 14 (reflect p),rowT 14 (reflect q)) =
      liftAt E D r (rowS 14 p,rowT 14 q) := by simp only [liftAt,flip_level]

end ThreeSat.Midpoint

