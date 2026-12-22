module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover06
import all TrackStair.ZCover06
public import TrackQuadrature.ZFinal06
import all TrackQuadrature.ZFinal06
public import TrackStairBound.W06
import all TrackStairBound.W06
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L06
import all TrackStairLow.L06
public import TrackSharpSum.Band06
import all TrackSharpSum.Band06
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ06
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band06 (shifts (grid band06 input06) band06) cutsZ06
      TrackPower.W06.prices).prices band06.r band06.s (quoted TrackPower.W06.prices) :=
  Span.prices covered TrackStairBound.W06.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band06 input06) band06
      (result band06 (shifts (grid band06 input06) band06) cutsZ06 TrackPower.W06.prices)) =
    TrackWindowScore.Z06.interval :=
  TrackWindowScore.Z06.interval_eq _
    (dualOK band06 _ cutsZ06 TrackPower.W06.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band06 _ cutsZ06 TrackPower.W06.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band06 input06 (result band06 (shifts (grid band06 input06) band06) cutsZ06 TrackPower.W06.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z06.passed


theorem ready : Ready band06 input06 :=
  ⟨cutsZ06, TrackPower.W06.prices, TrackReference.W06.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified06, TrackSharpSum.budget06⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ06
