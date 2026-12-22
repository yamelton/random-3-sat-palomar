module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths12
import all TrackStair.ZWidths12
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested12 : Verified false 4208512 980 4080 cutsZ12 124800000 :=
  verify false 4208512 980 4080 cutsZ12 124800000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits12 : ∀ i<980, cutsZ12 i ≤ 4080 := tested12.1

theorem budget12 : Budget 980 cutsZ12 124800000
    (f0 false 4208512) (f1 false 4208512) (rear 0) (rear 1) :=
  tested12.2

#print axioms budget12
end TrackSharpSum
