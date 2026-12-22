module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths03
import all TrackStair.ZWidths03
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested03 : Verified true 3200000 1320 5240 cutsZ03 16000000 :=
  verify true 3200000 1320 5240 cutsZ03 16000000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits03 : ∀ i<1320, cutsZ03 i ≤ 5240 := tested03.1

theorem budget03 : Budget 1320 cutsZ03 16000000
    (f0 true 3200000) (f1 true 3200000) (rear 0) (rear 1) :=
  tested03.2

#print axioms budget03
end TrackSharpSum
