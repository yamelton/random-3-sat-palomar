module
public import ThreeSat.Curvature.Wave
import all ThreeSat.Curvature.Wave
public import ThreeSat.Tint.Anchor
import all ThreeSat.Tint.Anchor
@[expose] public section


/-! Beam factors in the sample-gap majorant. Coordinates of mode one
use the additional central estimate. The diagonal case also uses the
curvature bound derived from the shortfall. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace TrackSharpValue
open ThreeSat ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal
open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Mesh
open ThreeSat.Tint hiding Chart
open ThreeSat.Blind
set_option maxHeartbeats 420000
set_option maxRecDepth 8192


def offset (p : Beam) : ℕ := if p.key.1=0 then 0 else 1

def slope (δ : ℝ) (p : Beam) : ℝ :=
  if p.key.1=0 then 52*(43*δ/60+(6576879/10^9)^2) else 39*δ/2

def basic (p : Beam) : ℝ :=
  if p.key.1=1 then min 27 (85*(Radar.colS p).val.im^2) else 27

def small (h : ℝ) (p : Beam) : ℝ :=
  if p.key.1=0 then 13*(h*(1+|(Radar.colS p).val.im|)+12735/10^7)
  else 13*h*(((p.key.1:ℝ)-1)/2+|(Radar.colS p).val.im|)

def front (pol : Bool) (δ : ℝ) (p : Beam) : ℝ :=
  if pol then min (basic p) (small δ p ^ 2 / 2) else min (basic p) (slope δ p ^ 2 * Curvature.coeff (Radar.colS p) ^ 2 / 2)

theorem basic_nn (p : Beam) : 0 ≤ basic p := by
  unfold basic
  split
  · exact le_min (by norm_num) (by positivity)
  · norm_num

theorem front_nn (pol : Bool) (δ : ℝ) (p : Beam) : 0 ≤ front pol δ p := by
  unfold front
  split
  · exact le_min (basic_nn _) (by positivity)
  · exact le_min (basic_nn _) (by positivity)

def Roof (E : Experiment) (r : ℝ≥0) (V : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 41 → Real.exp (Analytic.ceiling E.warning r ((j:ℝ)/2)) ≤ V j

def Pointwise (A B : Chart) (n s : ℕ) (E : Experiment) (pol : Bool) (r : ℝ≥0)
    (δ : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ j < s, Midpoint.sampleGap A B E (Tint.anchor E pol) r i j ≤
    (Radar.eta (beam A i))^2 * front pol δ (beam A i) *
      ((Radar.eta (beam B j))^2 * V ((beam B j).key.1 + offset (beam A i)))

#print axioms front_nn
end TrackSharpValue
