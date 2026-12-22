module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths14
import all TrackStair.ZWidths14
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested14 : Verified false 2308512 1140 4640 cutsZ14 44800000 :=
  verify false 2308512 1140 4640 cutsZ14 44800000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits14 : ∀ i<1140, cutsZ14 i ≤ 4640 := tested14.1

theorem budget14 : Budget 1140 cutsZ14 44800000
    (f0 false 2308512) (f1 false 2308512) (rear 0) (rear 1) :=
  tested14.2

#print axioms budget14
end TrackSharpSum
