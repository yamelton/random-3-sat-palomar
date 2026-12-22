module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover03
import all TrackStair.ZCover03
public import TrackQuadrature.ZFinal03
import all TrackQuadrature.ZFinal03
public import TrackStairBound.W03
import all TrackStairBound.W03
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L03
import all TrackStairLow.L03
public import TrackSharpSum.Band03
import all TrackSharpSum.Band03
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ03
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band03 (shifts (grid band03 input03) band03) cutsZ03
      TrackPower.W03.prices).prices band03.r band03.s (quoted TrackPower.W03.prices) :=
  Span.prices covered TrackStairBound.W03.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band03 input03) band03
      (result band03 (shifts (grid band03 input03) band03) cutsZ03 TrackPower.W03.prices)) =
    TrackWindowScore.Z03.interval :=
  TrackWindowScore.Z03.interval_eq _
    (dualOK band03 _ cutsZ03 TrackPower.W03.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band03 _ cutsZ03 TrackPower.W03.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band03 input03 (result band03 (shifts (grid band03 input03) band03) cutsZ03 TrackPower.W03.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z03.passed


theorem ready : Ready band03 input03 :=
  ⟨cutsZ03, TrackPower.W03.prices, TrackReference.W03.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified03, TrackSharpSum.budget03⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ03
