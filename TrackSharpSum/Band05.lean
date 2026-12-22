module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths05
import all TrackStair.ZWidths05
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested05 : Verified true 6500000 980 4080 cutsZ05 124800000 :=
  verify true 6500000 980 4080 cutsZ05 124800000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits05 : ∀ i<980, cutsZ05 i ≤ 4080 := tested05.1

theorem budget05 : Budget 980 cutsZ05 124800000
    (f0 true 6500000) (f1 true 6500000) (rear 0) (rear 1) :=
  tested05.2

#print axioms budget05
end TrackSharpSum
