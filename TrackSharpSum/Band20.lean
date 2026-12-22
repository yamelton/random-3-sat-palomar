module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths20
import all TrackStair.ZWidths20
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested20 : Verified false 168512 2280 8260 cutsZ20 176000 :=
  verify false 168512 2280 8260 cutsZ20 176000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits20 : ∀ i<2280, cutsZ20 i ≤ 8260 := tested20.1

theorem budget20 : Budget 2280 cutsZ20 176000
    (f0 false 168512) (f1 false 168512) (rear 0) (rear 1) :=
  tested20.2

#print axioms budget20
end TrackSharpSum
