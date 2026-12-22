module
public import TrackMidpoint.LowAfter
import all TrackMidpoint.LowAfter
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
@[expose] public section


/-! Composition for one band of the retained matrix certificate. -/
namespace TrackMidpoint.Low
open ThreeSat Packet Radar Cascade TrackBatch TrackPower.Dense
open TrackPower.Window (grid shifts view GridOK FormsOK)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def formsFor (b : Band) (X : Limit.Inputs) :=
  let G := grid b X
  smallForms rearData right.size b (radii left right G b) (view b (shifts G b)).prices

theorem band {b : Band} {X : Limit.Inputs} {x v d : Mat} {t : FormData}
    {sx gap theta : Nat} {U : Nat → Factor} {L W : Nat → Nat} {p : Gram.Plan}
    (hr : b.r ≤ 2600) (hb : Parameters b gap theta)
    (hg : GridOK (grid b X) x v d)
    (ht : FormsOK (formsFor b X) b.r t)
    (hs : sx = side b.r wideFront)
    (hl : Index.Segment (SliceOK b.r wideFront t sx) 0 525 L)
    (hu : Index.Segment (FactorOK d) 0 830 U)
    (hw : Index.Segment (RowOK gap theta U (get L)) 0 830 W)
    (hp : Gram.verify (lane W) 830 (2^45) (2^32) p = true) :
    lowCheck frontData left right (grid b X) b (formsFor b X) = true :=
  check hb hg hu (reduced_ok wide_correct hr ht hs hl) hw hp

#print axioms band
end TrackMidpoint.Low
