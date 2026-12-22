module
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackStair.ZWidths19
import all TrackStair.ZWidths19
@[expose] public section


namespace TrackSharpSum
open TrackPanelStair TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem tested19 : Verified false 283512 2000 7400 cutsZ19 576000 :=
  verify false 283512 2000 7400 cutsZ19 576000
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fits19 : ∀ i<2000, cutsZ19 i ≤ 7400 := tested19.1

theorem budget19 : Budget 2000 cutsZ19 576000
    (f0 false 283512) (f1 false 283512) (rear 0) (rear 1) :=
  tested19.2

#print axioms budget19
end TrackSharpSum
