module
public import TrackStairGrid.Spec
public import ThreeSat.Midpoint.Grid
@[expose] public section


namespace TrackStairGrid
open Finset

noncomputable def total (n : ℕ) (m : ℕ → ℕ) (v : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range (m i), v i j

end TrackStairGrid
