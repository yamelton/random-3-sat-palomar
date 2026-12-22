module
public import ThreeSat.Slope.Sample
import all ThreeSat.Slope.Sample
@[expose] public section


/-! A rectangular sheet with a varying number of active columns in each
row. The remaining cells have only a bounded quadratic coefficient. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace TrackStairValue
open ThreeSat ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal
open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Mesh
open ThreeSat.Tint hiding Chart
open ThreeSat.Euclid (Cap)
set_option maxHeartbeats 420000
set_option maxRecDepth 8192


structure Accurate (A B : Chart) (r s : ℕ) (m : ℕ → ℕ)
    (E H : Experiment) (ρ : ℝ≥0) (z : Mat) (X : Slope.Sheet) : Prop where
  width : ∀ i < r, m i ≤ s
  active : ∀ i < r, ∀ j < m i,
    Slope.Sound (rowLevel A B E ρ i j) (rowLevel A B H ρ i j)
      (Radar.root A B i j) (z i j) (get (X i) j)
  inactive : ∀ i < r, ∀ j < s, m i ≤ j →
    ∃ q : ℕ, q ≤ 65536 ∧ get (X i) j = ⟨q,0,0,0,0⟩

theorem Accurate.price {E H : Experiment} {ρ : ℝ≥0} {A B : Chart} {r s : ℕ}
    {m : ℕ → ℕ} {X : Slope.Sheet} {z : Mat} (h : Accurate A B r s m E H ρ z X) :
    ∀ i < r, ∀ j < s, Slope.field X Slope.cq i j ∈ Icc (0:ℝ) 1 := by
  intro i hi j hj
  by_cases h' : j < m i
  · exact (h.active i hi j h').dom
  obtain ⟨q,hq,he⟩ := h.inactive i hi j hj (le_of_not_gt h')
  rw [Slope.field,he]
  have hq' : (q:ℝ) ≤ 65536 := by exact_mod_cast hq
  norm_num [Slope.cq,Slope.unit,lift]
  exact ⟨by positivity,by linarith⟩

#print axioms Accurate.price
end TrackStairValue
