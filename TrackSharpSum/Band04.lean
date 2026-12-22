module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths04
import all TrackStair.ZWidths04
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested04 : Verified true 4700000 1130 4600 cutsZ04 48000000 :=
  verify true 4700000 1130 4600 cutsZ04 48000000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits04 : ∀ i<1130, cutsZ04 i ≤ 4600 := tested04.1

theorem budget04 : Budget 1130 cutsZ04 48000000
    (f0 true 4700000) (f1 true 4700000) (rear 0) (rear 1) :=
  tested04.2

#print axioms budget04
end TrackSharpSum
