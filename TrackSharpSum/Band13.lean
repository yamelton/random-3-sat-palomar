module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths13
import all TrackStair.ZWidths13
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested13 : Verified false 3208512 1030 4260 cutsZ13 89600000 :=
  verify false 3208512 1030 4260 cutsZ13 89600000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits13 : ∀ i<1030, cutsZ13 i ≤ 4260 := tested13.1

theorem budget13 : Budget 1030 cutsZ13 89600000
    (f0 false 3208512) (f1 false 3208512) (rear 0) (rear 1) :=
  tested13.2

#print axioms budget13
end TrackSharpSum
