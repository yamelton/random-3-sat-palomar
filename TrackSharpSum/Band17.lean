module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths17
import all TrackStair.ZWidths17
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested17 : Verified false 708512 1500 5820 cutsZ17 6080000 :=
  verify false 708512 1500 5820 cutsZ17 6080000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits17 : ∀ i<1500, cutsZ17 i ≤ 5820 := tested17.1

theorem budget17 : Budget 1500 cutsZ17 6080000
    (f0 false 708512) (f1 false 708512) (rear 0) (rear 1) :=
  tested17.2

#print axioms budget17
end TrackSharpSum
