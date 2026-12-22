module
public import TrackStair.Score
import all TrackStair.Score
public import TrackStairLow.Sharp
import all TrackStairLow.Sharp
public import TrackSharpSum.Rear
import all TrackSharpSum.Rear
@[expose] public section


/-! The numerical evidence for a window is independent of the common
analytical argument. The latter uses earlier certified estimates whose
checked proofs are substituted once for the whole family of windows. -/
namespace TrackStair
open ThreeSat Packet Radar Cascade TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Ready (b : Band) (X : Limit.Inputs) : Prop :=
  ∃ (m : Widths) (q : Words),
    ThreeSat.Window.early left right frontData rearData b (grid b X) (shifts (grid b X) b) = true ∧
    (∀ i < b.r, m i ≤ b.s) ∧
    PricesOK (result b (shifts (grid b X) b) m q).prices b.r b.s (quoted q) ∧
    Accepts b X (result b (shifts (grid b X) b) m q) ∧
    TrackStairLow.Verified b X q ∧
    TrackSharpSum.Budget b.r m b.omitted (TrackSharpFront.f0 b.pol (TrackStairLow.endpoint b))
      (TrackSharpFront.f1 b.pol (TrackStairLow.endpoint b)) (TrackSharpSum.rear 0) (TrackSharpSum.rear 1)

theorem Ready.proved {b : Band} {X : Limit.Inputs} (h : Ready b X) :
    ThreeSat.Window.Proved b.h0 b.h1 := by
  obtain ⟨m,q,he,hw,hp,hv,ht,hc⟩ := h
  exact TrackStairLow.sharp b X m q he hw hp hv ht TrackSharpSum.rear_table hc

#print axioms Ready
#print axioms Ready.proved
end TrackStair
