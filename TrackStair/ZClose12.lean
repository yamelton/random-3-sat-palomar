module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover12
import all TrackStair.ZCover12
public import TrackQuadrature.ZFinal12
import all TrackQuadrature.ZFinal12
public import TrackStairBound.W12
import all TrackStairBound.W12
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L12
import all TrackStairLow.L12
public import TrackSharpSum.Band12
import all TrackSharpSum.Band12
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ12
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band12 (shifts (grid band12 input12) band12) cutsZ12
      TrackPower.W12.prices).prices band12.r band12.s (quoted TrackPower.W12.prices) :=
  Span.prices covered TrackStairBound.W12.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band12 input12) band12
      (result band12 (shifts (grid band12 input12) band12) cutsZ12 TrackPower.W12.prices)) =
    TrackWindowScore.Z12.interval :=
  TrackWindowScore.Z12.interval_eq _
    (dualOK band12 _ cutsZ12 TrackPower.W12.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band12 _ cutsZ12 TrackPower.W12.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band12 input12 (result band12 (shifts (grid band12 input12) band12) cutsZ12 TrackPower.W12.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z12.passed


theorem ready : Ready band12 input12 :=
  ⟨cutsZ12, TrackPower.W12.prices, TrackReference.W12.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified12, TrackSharpSum.budget12⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ12
