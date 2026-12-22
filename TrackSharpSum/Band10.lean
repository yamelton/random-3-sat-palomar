module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths10
import all TrackStair.ZWidths10
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested10 : Verified false 6308512 850 3640 cutsZ10 297600000 :=
  verify false 6308512 850 3640 cutsZ10 297600000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits10 : ∀ i<850, cutsZ10 i ≤ 3640 := tested10.1

theorem budget10 : Budget 850 cutsZ10 297600000
    (f0 false 6308512) (f1 false 6308512) (rear 0) (rear 1) :=
  tested10.2

#print axioms budget10
end TrackSharpSum
