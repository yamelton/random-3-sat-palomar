module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths15
import all TrackStair.ZWidths15
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested15 : Verified false 1608512 1200 4820 cutsZ15 32000000 :=
  verify false 1608512 1200 4820 cutsZ15 32000000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits15 : ∀ i<1200, cutsZ15 i ≤ 4820 := tested15.1

theorem budget15 : Budget 1200 cutsZ15 32000000
    (f0 false 1608512) (f1 false 1608512) (rear 0) (rear 1) :=
  tested15.2

#print axioms budget15
end TrackSharpSum
