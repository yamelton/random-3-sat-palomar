module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths07
import all TrackStair.ZWidths07
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested07 : Verified true 10500000 840 3600 cutsZ07 320000000 :=
  verify true 10500000 840 3600 cutsZ07 320000000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits07 : ∀ i<840, cutsZ07 i ≤ 3600 := tested07.1

theorem budget07 : Budget 840 cutsZ07 320000000
    (f0 true 10500000) (f1 true 10500000) (rear 0) (rear 1) :=
  tested07.2

#print axioms budget07
end TrackSharpSum
