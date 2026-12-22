module
public import TrackStair.Ready
import all TrackStair.Ready
public import TrackStair.ZCover04
import all TrackStair.ZCover04
public import TrackQuadrature.ZFinal04
import all TrackQuadrature.ZFinal04
public import TrackStairBound.W04
import all TrackStairBound.W04
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackStairLow.L04
import all TrackStairLow.L04
public import TrackSharpSum.Band04
import all TrackSharpSum.Band04
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


namespace TrackStair.WZ04
open ThreeSat Packet Radar Cascade ThreeSat.Window TrackPower.Window TrackPanelStair
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem prices_ok :
    PricesOK (result band04 (shifts (grid band04 input04) band04) cutsZ04
      TrackPower.W04.prices).prices band04.r band04.s (quoted TrackPower.W04.prices) :=
  Span.prices covered TrackStairBound.W04.bounded

theorem scored :
    TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band04 input04) band04
      (result band04 (shifts (grid band04 input04) band04) cutsZ04 TrackPower.W04.prices)) =
    TrackWindowScore.Z04.interval :=
  TrackWindowScore.Z04.interval_eq _
    (dualOK band04 _ cutsZ04 TrackPower.W04.prices bags tapes dual covered
      (by decide +kernel) mix_ok final_ok)
    (Span.tally band04 _ cutsZ04 TrackPower.W04.prices bags vp vn a2 b2 e2 covered counted)

theorem score_ok :
    Accepts band04 input04 (result band04 (shifts (grid band04 input04) band04) cutsZ04 TrackPower.W04.prices) :=
  TrackWindowScore.upper_of_bounds scored TrackWindowScore.Z04.passed

theorem floors :
    (fun p : Int × Int => (p.1*10^12/Enclosure.D, p.2*10^12/Enclosure.D))
      (TrackWindowScore.endpoints (Value.score left right ThreeSat.Window.Seed.initial (grid band04 input04) band04
      (result band04 (shifts (grid band04 input04) band04) cutsZ04 TrackPower.W04.prices))) =
    (-98203623,-98196959) := by
  rw [scored]
  decide +kernel

#print axioms floors

theorem ready : Ready band04 input04 :=
  ⟨cutsZ04, TrackPower.W04.prices, TrackReference.W04.early, Span.width covered,
    prices_ok, score_ok, TrackStairLow.verified04, TrackSharpSum.budget04⟩

#print axioms prices_ok
#print axioms scored
#print axioms score_ok
#print axioms ready
end TrackStair.WZ04
