module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover19
import all TrackStair.ZCover19
public import TrackQuadrature.ZFinal19
import all TrackQuadrature.ZFinal19
public import TrackStairBound.W19
import all TrackStairBound.W19
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L19
import all TrackStairLow.L19
public import TrackSharpSum.Band19
import all TrackSharpSum.Band19
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ19
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band19 (shifts (grid band19 input19) band19) cutsZ19
      TrackPower.W19.prices).prices band19.r band19.s (quoted TrackPower.W19.prices) :=
  Span.prices covered TrackStairBound.W19.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band19 input19) band19
      (result band19 (shifts (grid band19 input19) band19) cutsZ19 TrackPower.W19.prices)) =
    TrackWindowScore.Z19.interval :=
  TrackWindowScore.Z19.interval_eq _
    (dualOK band19 _ cutsZ19 TrackPower.W19.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band19 _ cutsZ19 TrackPower.W19.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band19 input19 (result band19 (shifts (grid band19 input19) band19) cutsZ19 TrackPower.W19.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z19.passed


theorem ready : Ready band19 input19 :=
  ⟨cutsZ19, TrackPower.W19.prices, TrackReference.W19.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified19, TrackSharpSum.budget19⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ19
