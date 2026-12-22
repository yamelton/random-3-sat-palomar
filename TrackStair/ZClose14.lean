module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover14
import all TrackStair.ZCover14
public import TrackQuadrature.ZFinal14
import all TrackQuadrature.ZFinal14
public import TrackStairBound.W14
import all TrackStairBound.W14
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L14
import all TrackStairLow.L14
public import TrackSharpSum.Band14
import all TrackSharpSum.Band14
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ14
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band14 (shifts (grid band14 input14) band14) cutsZ14
      TrackPower.W14.prices).prices band14.r band14.s (quoted TrackPower.W14.prices) :=
  Span.prices covered TrackStairBound.W14.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band14 input14) band14
      (result band14 (shifts (grid band14 input14) band14) cutsZ14 TrackPower.W14.prices)) =
    TrackWindowScore.Z14.interval :=
  TrackWindowScore.Z14.interval_eq _
    (dualOK band14 _ cutsZ14 TrackPower.W14.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band14 _ cutsZ14 TrackPower.W14.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band14 input14 (result band14 (shifts (grid band14 input14) band14) cutsZ14 TrackPower.W14.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z14.passed


theorem ready : Ready band14 input14 :=
  ⟨cutsZ14, TrackPower.W14.prices, TrackReference.W14.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified14, TrackSharpSum.budget14⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ14
