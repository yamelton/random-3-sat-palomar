module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover18
import all TrackStair.ZCover18
public import TrackQuadrature.ZFinal18
import all TrackQuadrature.ZFinal18
public import TrackStairBound.W18
import all TrackStairBound.W18
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L18
import all TrackStairLow.L18
public import TrackSharpSum.Band18
import all TrackSharpSum.Band18
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ18
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band18 (shifts (grid band18 input18) band18) cutsZ18
      TrackPower.W18.prices).prices band18.r band18.s (quoted TrackPower.W18.prices) :=
  Span.prices covered TrackStairBound.W18.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band18 input18) band18
      (result band18 (shifts (grid band18 input18) band18) cutsZ18 TrackPower.W18.prices)) =
    TrackWindowScore.Z18.interval :=
  TrackWindowScore.Z18.interval_eq _
    (dualOK band18 _ cutsZ18 TrackPower.W18.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band18 _ cutsZ18 TrackPower.W18.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band18 input18 (result band18 (shifts (grid band18 input18) band18) cutsZ18 TrackPower.W18.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z18.passed


theorem ready : Ready band18 input18 :=
  ⟨cutsZ18, TrackPower.W18.prices, TrackReference.W18.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified18, TrackSharpSum.budget18⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ18
