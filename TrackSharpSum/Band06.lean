module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths06
import all TrackStair.ZWidths06
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested06 : Verified true 8500000 910 3860 cutsZ06 192000000 :=
  verify true 8500000 910 3860 cutsZ06 192000000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits06 : ∀ i<910, cutsZ06 i ≤ 3860 := tested06.1

theorem budget06 : Budget 910 cutsZ06 192000000
    (f0 true 8500000) (f1 true 8500000) (rear 0) (rear 1) :=
  tested06.2

#print axioms budget06
end TrackSharpSum
