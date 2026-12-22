module
public import TrackStairGrid.Conclude
import all TrackStairGrid.Conclude
public import TrackStairLow.End
import all TrackStairLow.End
@[expose] public section


/-! A single statement tying the score to the retained cells.
The price word is the complete word, including its omitted suffix.
Every other field is taken from the retained prefix. -/
namespace TrackStair
open ThreeSat Packet Radar Cascade Enclosure TrackPower TrackPower.Window TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Accepts (b : Band) (X : Limit.Inputs) (z : Slope.Result) : Prop :=
  decide ((Value.score left right ThreeSat.Window.Seed.initial (grid b X) b z).hi *
    10^9 ≤ -54*D) = true

theorem certifiedScore (b : Band) (X : Limit.Inputs) (m : Widths) (q : Words)
    (x : ℕ → Bag) (t : ℕ → Duet) (z : Mat) (vp vn a2 b2 e2 : ℕ)
    (h : Span b (shifts (grid b X) b) m q x 0 b.r)
    (hd : (Nat.ble 1 b.r && Nat.ble b.r 2600 && Nat.ble b.s 11200) = true)
    (ht : MixOK b.r (decoded m x) t) (hz : FinalOK frontColumns b.r t z)
    (hn : countFields b.r x vp vn a2 b2 e2 = true)
    (hv : ∀ a : Slope.Result, DualOK a.dual z → TotalsOK a.sum vp vn a2 b2 e2 → Accepts b X a) :
    Accepts b X (result b (shifts (grid b X) b) m q) :=
  hv _ (dualOK b _ m q x t z h hd ht hz) (Span.tally b _ m q x vp vn a2 b2 e2 h hn)

#print axioms certifiedScore
end TrackStair
