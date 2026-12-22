module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover07
import all TrackStair.ZCover07
public import TrackQuadrature.ZFinal07
import all TrackQuadrature.ZFinal07
public import TrackStairBound.W07
import all TrackStairBound.W07
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L07
import all TrackStairLow.L07
public import TrackSharpSum.Band07
import all TrackSharpSum.Band07
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ07
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band07 (shifts (grid band07 input07) band07) cutsZ07
      TrackPower.W07.prices).prices band07.r band07.s (quoted TrackPower.W07.prices) :=
  Span.prices covered TrackStairBound.W07.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band07 input07) band07
      (result band07 (shifts (grid band07 input07) band07) cutsZ07 TrackPower.W07.prices)) =
    TrackWindowScore.Z07.interval :=
  TrackWindowScore.Z07.interval_eq _
    (dualOK band07 _ cutsZ07 TrackPower.W07.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band07 _ cutsZ07 TrackPower.W07.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band07 input07 (result band07 (shifts (grid band07 input07) band07) cutsZ07 TrackPower.W07.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z07.passed


theorem ready : Ready band07 input07 :=
  ⟨cutsZ07, TrackPower.W07.prices, TrackReference.W07.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified07, TrackSharpSum.budget07⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ07
