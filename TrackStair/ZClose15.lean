module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover15
import all TrackStair.ZCover15
public import TrackQuadrature.ZFinal15
import all TrackQuadrature.ZFinal15
public import TrackStairBound.W15
import all TrackStairBound.W15
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L15
import all TrackStairLow.L15
public import TrackSharpSum.Band15
import all TrackSharpSum.Band15
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ15
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band15 (shifts (grid band15 input15) band15) cutsZ15
      TrackPower.W15.prices).prices band15.r band15.s (quoted TrackPower.W15.prices) :=
  Span.prices covered TrackStairBound.W15.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band15 input15) band15
      (result band15 (shifts (grid band15 input15) band15) cutsZ15 TrackPower.W15.prices)) =
    TrackWindowScore.Z15.interval :=
  TrackWindowScore.Z15.interval_eq _
    (dualOK band15 _ cutsZ15 TrackPower.W15.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band15 _ cutsZ15 TrackPower.W15.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band15 input15 (result band15 (shifts (grid band15 input15) band15) cutsZ15 TrackPower.W15.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z15.passed


theorem ready : Ready band15 input15 :=
  ⟨cutsZ15, TrackPower.W15.prices, TrackReference.W15.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified15, TrackSharpSum.budget15⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ15
