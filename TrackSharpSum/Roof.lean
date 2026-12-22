module
public import TrackSharpSum.Spec
import all TrackSharpSum.Spec
public import TrackSharpSum.Numbers
import all TrackSharpSum.Numbers
@[expose] public section


namespace TrackSharpSum

noncomputable def V (k : ℕ) : ℝ := (Vnum k : ℝ)/10000

theorem V_nonneg (k : ℕ) : 0 ≤ V k := by unfold V; positivity

end TrackSharpSum
