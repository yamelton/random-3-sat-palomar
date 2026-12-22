module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover11
import all TrackStair.ZCover11
public import TrackQuadrature.ZFinal11
import all TrackQuadrature.ZFinal11
public import TrackStairBound.W11
import all TrackStairBound.W11
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L11
import all TrackStairLow.L11
public import TrackSharpSum.Band11
import all TrackSharpSum.Band11
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ11
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band11 (shifts (grid band11 input11) band11) cutsZ11
      TrackPower.W11.prices).prices band11.r band11.s (quoted TrackPower.W11.prices) :=
  Span.prices covered TrackStairBound.W11.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band11 input11) band11
      (result band11 (shifts (grid band11 input11) band11) cutsZ11 TrackPower.W11.prices)) =
    TrackWindowScore.Z11.interval :=
  TrackWindowScore.Z11.interval_eq _
    (dualOK band11 _ cutsZ11 TrackPower.W11.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band11 _ cutsZ11 TrackPower.W11.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band11 input11 (result band11 (shifts (grid band11 input11) band11) cutsZ11 TrackPower.W11.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z11.passed


theorem ready : Ready band11 input11 :=
  ⟨cutsZ11, TrackPower.W11.prices, TrackReference.W11.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified11, TrackSharpSum.budget11⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ11
