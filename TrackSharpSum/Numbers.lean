module
public import TrackSlope.Roofs
import all TrackSlope.Roofs
@[expose] public section


/-! Round the already certified exponential ceilings upward to units of
one ten-thousandth. Mode zero is bounded by one. -/
namespace TrackSharpSum

noncomputable def Vnum (k : ℕ) : ℕ :=
  if k = 0 then 10000 else
    (10000*(TrackSlope.unpackRoof TrackSlope.roofBase (k-1)).hi + 2^96 - 1) / 2^96

end TrackSharpSum
