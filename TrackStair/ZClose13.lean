module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover13
import all TrackStair.ZCover13
public import TrackQuadrature.ZFinal13
import all TrackQuadrature.ZFinal13
public import TrackStairBound.W13
import all TrackStairBound.W13
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L13
import all TrackStairLow.L13
public import TrackSharpSum.Band13
import all TrackSharpSum.Band13
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ13
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band13 (shifts (grid band13 input13) band13) cutsZ13
      TrackPower.W13.prices).prices band13.r band13.s (quoted TrackPower.W13.prices) :=
  Span.prices covered TrackStairBound.W13.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band13 input13) band13
      (result band13 (shifts (grid band13 input13) band13) cutsZ13 TrackPower.W13.prices)) =
    TrackWindowScore.Z13.interval :=
  TrackWindowScore.Z13.interval_eq _
    (dualOK band13 _ cutsZ13 TrackPower.W13.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band13 _ cutsZ13 TrackPower.W13.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band13 input13 (result band13 (shifts (grid band13 input13) band13) cutsZ13 TrackPower.W13.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z13.passed


theorem ready : Ready band13 input13 :=
  ⟨cutsZ13, TrackPower.W13.prices, TrackReference.W13.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified13, TrackSharpSum.budget13⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ13
