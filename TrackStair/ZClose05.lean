module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover05
import all TrackStair.ZCover05
public import TrackQuadrature.ZFinal05
import all TrackQuadrature.ZFinal05
public import TrackStairBound.W05
import all TrackStairBound.W05
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L05
import all TrackStairLow.L05
public import TrackSharpSum.Band05
import all TrackSharpSum.Band05
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ05
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band05 (shifts (grid band05 input05) band05) cutsZ05
      TrackPower.W05.prices).prices band05.r band05.s (quoted TrackPower.W05.prices) :=
  Span.prices covered TrackStairBound.W05.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band05 input05) band05
      (result band05 (shifts (grid band05 input05) band05) cutsZ05 TrackPower.W05.prices)) =
    TrackWindowScore.Z05.interval :=
  TrackWindowScore.Z05.interval_eq _
    (dualOK band05 _ cutsZ05 TrackPower.W05.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band05 _ cutsZ05 TrackPower.W05.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band05 input05 (result band05 (shifts (grid band05 input05) band05) cutsZ05 TrackPower.W05.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z05.passed


theorem ready : Ready band05 input05 :=
  ⟨cutsZ05, TrackPower.W05.prices, TrackReference.W05.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified05, TrackSharpSum.budget05⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ05
