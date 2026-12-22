module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover09
import all TrackStair.ZCover09
public import TrackQuadrature.ZFinal09
import all TrackQuadrature.ZFinal09
public import TrackStairBound.W09
import all TrackStairBound.W09
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L09
import all TrackStairLow.L09
public import TrackSharpSum.Band09
import all TrackSharpSum.Band09
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ09
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band09 (shifts (grid band09 input09) band09) cutsZ09
      TrackPower.W09.prices).prices band09.r band09.s (quoted TrackPower.W09.prices) :=
  Span.prices covered TrackStairBound.W09.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band09 input09) band09
      (result band09 (shifts (grid band09 input09) band09) cutsZ09 TrackPower.W09.prices)) =
    TrackWindowScore.Z09.interval :=
  TrackWindowScore.Z09.interval_eq _
    (dualOK band09 _ cutsZ09 TrackPower.W09.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band09 _ cutsZ09 TrackPower.W09.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band09 input09 (result band09 (shifts (grid band09 input09) band09) cutsZ09 TrackPower.W09.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z09.passed


theorem ready : Ready band09 input09 :=
  ⟨cutsZ09, TrackPower.W09.prices, TrackReference.W09.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified09, TrackSharpSum.budget09⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ09
