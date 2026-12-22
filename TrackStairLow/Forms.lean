module
public import TrackBatch.FormsFinish
import all TrackBatch.FormsFinish
public import TrackMidpoint.LowCompletion
import all TrackMidpoint.LowCompletion
public import TrackStair.Model
import all TrackStair.Model
@[expose] public section


/-! The two matrix replays depend on the exact integer prices. The
first-order terms of the sheet and its active mask are irrelevant. -/
namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackBatch TrackMidpoint TrackStair
open TrackPower.Window (PricesOK FormsOK GridOK grid)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option Elab.async false

def formsFor (b : Band) (X : Limit.Inputs) (T : Array Linear.Big) :=
  smallForms rearData right.size b (radii left right (grid b X) b) T

def Verified (b : Band) (X : Limit.Inputs) (q : TrackPower.Window.Words) : Prop :=
  ∀ {T : Array Linear.Big}, PricesOK T b.r b.s (quoted q) →
    Cascade.verify frontData rearData left right (grid b X) b T = true

namespace Forms
open TrackBatch.Forms

theorem finish {b : Band} {input : Limit.Inputs} {f : Nat} {T : Array Linear.Big}
    {r prices words : Nat → Nat} {xs : Parts}
    (hm : Packet.right.size = 91) (hf : b.f = (f:Int)) (hl : f < 1000000) (hs : b.s ≤ 10000)
    (hv : ∀ j < 91, Linear.val (Cascade.radii Packet.left Packet.right
        (grid b input) b) j = (r j:Int))
    (hb : ∀ j, r j < 2^52)
    (hx : Scale.Groups r 0 b.s rearPackBlocks xs)
    (hw : Index.Segment (FormRow f b.s xs prices) 0 b.r words)
    (hp : PricesOK T b.r b.s (quoted prices)) :
    FormsOK (formsFor b input T) b.r (formAt words) := by
  have hz : Scale.Radii (Cascade.radii Packet.left Packet.right (grid b input) b) r :=
    ⟨fun j _ => le_trans (hb j).le (by decide),hv⟩
  have he := Scale.packed (n:=b.s) (xs:=xs) hz rear_rep hx
  unfold formsFor
  rw [hm]
  exact complete hf hl hs he hp hw

end Forms

open TrackMidpoint.Low TrackPower.Dense

theorem band {b : Band} {X : Limit.Inputs} {T : Array Linear.Big} {x v d : Low.Mat} {t : FormData}
    {sx gap theta : Nat} {U : Nat → Factor} {L W : Nat → Nat} {p : Gram.Plan}
    (hr : b.r ≤ 2600) (hb : Parameters b gap theta)
    (hg : GridOK (grid b X) x v d)
    (ht : FormsOK (TrackStairLow.formsFor b X T) b.r t)
    (hs : sx = side b.r wideFront)
    (hl : Index.Segment (SliceOK b.r wideFront t sx) 0 525 L)
    (hu : Index.Segment (FactorOK d) 0 830 U)
    (hw : Index.Segment (RowOK gap theta U (Low.get L)) 0 830 W)
    (hp : Gram.verify (lane W) 830 (2^45) (2^32) p = true) :
    lowCheck frontData left right (grid b X) b (TrackStairLow.formsFor b X T) = true :=
  Low.check hb hg hu (reduced_ok wide_correct hr ht hs hl) hw hp

theorem combine {b : Band} {X : Limit.Inputs} {T : Array Linear.Big}
    (hs : scales left right (grid b X) b (radii left right (grid b X) b) = true)
    (ha : angle left right (grid b X) b = true)
    (hh : highCheck rearData right.size b.s b (radii left right (grid b X) b)
      (maxQ T b.r b.s) = true)
    (hl : lowCheck frontData left right (grid b X) b (TrackStairLow.formsFor b X T) = true) :
    Cascade.verify frontData rearData left right (grid b X) b T = true := by
  rw [Cascade.verify]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨hs,ha⟩,hh⟩,hl⟩

#print axioms TrackStairLow.Forms.finish
#print axioms band
#print axioms combine
end TrackStairLow
