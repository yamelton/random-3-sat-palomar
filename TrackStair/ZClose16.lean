module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover16
import all TrackStair.ZCover16
public import TrackQuadrature.ZFinal16
import all TrackQuadrature.ZFinal16
public import TrackStairBound.W16
import all TrackStairBound.W16
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L16
import all TrackStairLow.L16
public import TrackSharpSum.Band16
import all TrackSharpSum.Band16
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ16
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band16 (shifts (grid band16 input16) band16) cutsZ16
      TrackPower.W16.prices).prices band16.r band16.s (quoted TrackPower.W16.prices) :=
  Span.prices covered TrackStairBound.W16.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band16 input16) band16
      (result band16 (shifts (grid band16 input16) band16) cutsZ16 TrackPower.W16.prices)) =
    TrackWindowScore.Z16.interval :=
  TrackWindowScore.Z16.interval_eq _
    (dualOK band16 _ cutsZ16 TrackPower.W16.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band16 _ cutsZ16 TrackPower.W16.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band16 input16 (result band16 (shifts (grid band16 input16) band16) cutsZ16 TrackPower.W16.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z16.passed


theorem ready : Ready band16 input16 :=
  ⟨cutsZ16, TrackPower.W16.prices, TrackReference.W16.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified16, TrackSharpSum.budget16⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ16
