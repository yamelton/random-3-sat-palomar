module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover08
import all TrackStair.ZCover08
public import TrackQuadrature.ZFinal08
import all TrackQuadrature.ZFinal08
public import TrackStairBound.W08
import all TrackStairBound.W08
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L08
import all TrackStairLow.L08
public import TrackSharpSum.Band08
import all TrackSharpSum.Band08
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ08
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band08 (shifts (grid band08 input08) band08) cutsZ08
      TrackPower.W08.prices).prices band08.r band08.s (quoted TrackPower.W08.prices) :=
  Span.prices covered TrackStairBound.W08.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band08 input08) band08
      (result band08 (shifts (grid band08 input08) band08) cutsZ08 TrackPower.W08.prices)) =
    TrackWindowScore.Z08.interval :=
  TrackWindowScore.Z08.interval_eq _
    (dualOK band08 _ cutsZ08 TrackPower.W08.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band08 _ cutsZ08 TrackPower.W08.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band08 input08 (result band08 (shifts (grid band08 input08) band08) cutsZ08 TrackPower.W08.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z08.passed


theorem ready : Ready band08 input08 :=
  ⟨cutsZ08, TrackPower.W08.prices, TrackReference.W08.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified08, TrackSharpSum.budget08⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ08
