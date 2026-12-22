module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths18
import all TrackStair.ZWidths18
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested18 : Verified false 458512 1730 6540 cutsZ18 2016000 :=
  verify false 458512 1730 6540 cutsZ18 2016000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits18 : ∀ i<1730, cutsZ18 i ≤ 6540 := tested18.1

theorem budget18 : Budget 1730 cutsZ18 2016000
    (f0 false 458512) (f1 false 458512) (rear 0) (rear 1) :=
  tested18.2

#print axioms budget18
end TrackSharpSum
