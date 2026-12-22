module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover17
import all TrackStair.ZCover17
public import TrackQuadrature.ZFinal17
import all TrackQuadrature.ZFinal17
public import TrackStairBound.W17
import all TrackStairBound.W17
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L17
import all TrackStairLow.L17
public import TrackSharpSum.Band17
import all TrackSharpSum.Band17
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ17
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band17 (shifts (grid band17 input17) band17) cutsZ17
      TrackPower.W17.prices).prices band17.r band17.s (quoted TrackPower.W17.prices) :=
  Span.prices covered TrackStairBound.W17.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band17 input17) band17
      (result band17 (shifts (grid band17 input17) band17) cutsZ17 TrackPower.W17.prices)) =
    TrackWindowScore.Z17.interval :=
  TrackWindowScore.Z17.interval_eq _
    (dualOK band17 _ cutsZ17 TrackPower.W17.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band17 _ cutsZ17 TrackPower.W17.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band17 input17 (result band17 (shifts (grid band17 input17) band17) cutsZ17 TrackPower.W17.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z17.passed


theorem ready : Ready band17 input17 :=
  ⟨cutsZ17, TrackPower.W17.prices, TrackReference.W17.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified17, TrackSharpSum.budget17⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ17
