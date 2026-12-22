module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths09
import all TrackStair.ZWidths09
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested09 : Verified false 7708512 830 3560 cutsZ09 352000000 :=
  verify false 7708512 830 3560 cutsZ09 352000000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits09 : ∀ i<830, cutsZ09 i ≤ 3560 := tested09.1

theorem budget09 : Budget 830 cutsZ09 352000000
    (f0 false 7708512) (f1 false 7708512) (rear 0) (rear 1) :=
  tested09.2

#print axioms budget09
end TrackSharpSum
