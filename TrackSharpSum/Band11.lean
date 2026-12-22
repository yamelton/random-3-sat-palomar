module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths11
import all TrackStair.ZWidths11
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested11 : Verified false 5208512 880 3760 cutsZ11 236800000 :=
  verify false 5208512 880 3760 cutsZ11 236800000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits11 : ∀ i<880, cutsZ11 i ≤ 3760 := tested11.1

theorem budget11 : Budget 880 cutsZ11 236800000
    (f0 false 5208512) (f1 false 5208512) (rear 0) (rear 1) :=
  tested11.2

#print axioms budget11
end TrackSharpSum
