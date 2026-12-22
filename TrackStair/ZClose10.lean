module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover10
import all TrackStair.ZCover10
public import TrackQuadrature.ZFinal10
import all TrackQuadrature.ZFinal10
public import TrackStairBound.W10
import all TrackStairBound.W10
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L10
import all TrackStairLow.L10
public import TrackSharpSum.Band10
import all TrackSharpSum.Band10
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ10
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band10 (shifts (grid band10 input10) band10) cutsZ10
      TrackPower.W10.prices).prices band10.r band10.s (quoted TrackPower.W10.prices) :=
  Span.prices covered TrackStairBound.W10.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band10 input10) band10
      (result band10 (shifts (grid band10 input10) band10) cutsZ10 TrackPower.W10.prices)) =
    TrackWindowScore.Z10.interval :=
  TrackWindowScore.Z10.interval_eq _
    (dualOK band10 _ cutsZ10 TrackPower.W10.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band10 _ cutsZ10 TrackPower.W10.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band10 input10 (result band10 (shifts (grid band10 input10) band10) cutsZ10 TrackPower.W10.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z10.passed


theorem ready : Ready band10 input10 :=
  ⟨cutsZ10, TrackPower.W10.prices, TrackReference.W10.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified10, TrackSharpSum.budget10⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ10
