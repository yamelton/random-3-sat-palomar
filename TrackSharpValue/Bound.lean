module
public import TrackSharpValue.Gap
import all TrackSharpValue.Gap
public import TrackSharpPos.Bound
import all TrackSharpPos.Bound
public import TrackSharpZero.Bound
import all TrackSharpZero.Bound
public import TrackSharpSmall.Bound
import all TrackSharpSmall.Bound
@[expose] public section


/-! The numerical front factor takes the upper height parameter in
the hard-anchor case and the upper shortfall parameter in the diagonal case. -/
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


variable {E : Experiment} {r : ℝ≥0} {pol : Bool} {δ : ℝ}
    {V : ℕ → ℝ} {A B : Chart} {n s : ℕ}

def Control (E : Experiment) (pol : Bool) (δ : ℝ) : Prop :=
  if pol then Coordinate.mass E.warning ≤ 2547/10^4 ∧ Coordinate.H E.warning ≤ δ
  else Curvature.Prior E ∧ Curvature.shortfall E.warning ≤ δ

theorem distance (h : E.Calibrated) (hr : 2*(r:ℝ) ≤ 13) (hc : Control E pol δ) :
    Distance E pol r δ := by
  intro p q
  cases pol with
  | false =>
    change Curvature.Prior E ∧ Curvature.shortfall E.warning ≤ δ at hc
    change |level E.warning r (colS p) (colT q) - level (Blind.diag E).warning r
      (colS p) (colT q)| ≤ slope δ p * Curvature.coeff (colS p)
    unfold slope colS Mesh.rowS
    by_cases hz : p.key.1=0
    · rw [if_pos hz,hz]
      exact TrackSharpZero.zero h hc.1 hr hc.2 _ _
    · rw [if_neg hz]
      exact TrackSharpPos.positive h hr hc.2 (Nat.pos_of_ne_zero hz) _ _
  | true =>
    change Coordinate.mass E.warning ≤ 2547/10^4 ∧ Coordinate.H E.warning ≤ δ at hc
    have hh := TrackSharpSmall.small h hr hc.1 hc.2 p.key.1
      (Mesh.abscissa D0 p.key.2) (colT q)
    rw [if_pos rfl,small]
    by_cases hz : p.key.1=0
    · rw [if_pos hz] at hh ⊢
      exact hh
    · rw [if_neg hz] at hh ⊢
      rw [← mul_assoc] at hh
      exact hh

theorem pointwise (h : E.Calibrated) (hs : Safe E.warning r) (hv : Roof E r V)
    (hb : ∀ j < s, (beam B j).key.1 ≤ 40) (hc : Control E pol δ) :
    Pointwise A B n s E pol r δ V :=
  pointwise_of_distance h hs hv hb (distance h hs.rate hc)

#print axioms pointwise
end TrackSharpValue
