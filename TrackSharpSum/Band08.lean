module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths08
import all TrackStair.ZWidths08
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested08 : Verified true 12200000 860 3680 cutsZ08 278400000 :=
  verify true 12200000 860 3680 cutsZ08 278400000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits08 : ∀ i<860, cutsZ08 i ≤ 3680 := tested08.1

theorem budget08 : Budget 860 cutsZ08 278400000
    (f0 true 12200000) (f1 true 12200000) (rear 0) (rear 1) :=
  tested08.2

#print axioms budget08
end TrackSharpSum
