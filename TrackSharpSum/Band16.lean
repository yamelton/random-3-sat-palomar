module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths16
import all TrackStair.ZWidths16
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested16 : Verified false 1108512 1400 5480 cutsZ16 10560000 :=
  verify false 1108512 1400 5480 cutsZ16 10560000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits16 : ∀ i<1400, cutsZ16 i ≤ 5480 := tested16.1

theorem budget16 : Budget 1400 cutsZ16 10560000
    (f0 false 1108512) (f1 false 1108512) (rear 0) (rear 1) :=
  tested16.2

#print axioms budget16
end TrackSharpSum
