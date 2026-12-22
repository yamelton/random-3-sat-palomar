module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover20
import all TrackStair.ZCover20
public import TrackQuadrature.ZFinal20
import all TrackQuadrature.ZFinal20
public import TrackStairBound.W20
import all TrackStairBound.W20
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L20
import all TrackStairLow.L20
public import TrackSharpSum.Band20
import all TrackSharpSum.Band20
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ20
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band20 (shifts (grid band20 input20) band20) cutsZ20
      TrackPower.W20.prices).prices band20.r band20.s (quoted TrackPower.W20.prices) :=
  Span.prices covered TrackStairBound.W20.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band20 input20) band20
      (result band20 (shifts (grid band20 input20) band20) cutsZ20 TrackPower.W20.prices)) =
    TrackWindowScore.Z20.interval :=
  TrackWindowScore.Z20.interval_eq _
    (dualOK band20 _ cutsZ20 TrackPower.W20.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band20 _ cutsZ20 TrackPower.W20.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band20 input20 (result band20 (shifts (grid band20 input20) band20) cutsZ20 TrackPower.W20.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z20.passed

theorem floors :
    (fun p : Int × Int => (p.1*10^12/Enclosure.D, p.2*10^12/Enclosure.D))
      (TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band20 input20) band20
      (result band20 (shifts (grid band20 input20) band20) cutsZ20 TrackPower.W20.prices))) =
    (-382277,-379799) := by
  rw [scored]
  decide +kernel

#print axioms floors

theorem ready : Ready band20 input20 :=
  ⟨cutsZ20, TrackPower.W20.prices, TrackReference.W20.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified20, TrackSharpSum.budget20⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ20
