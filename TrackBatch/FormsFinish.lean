module
public import TrackBatch.FormsGenerator
import all TrackBatch.FormsGenerator
@[expose] public section


/-! Lift the packed replay to the published per-band statement. This
keeps the price hypothesis separate so that price verification and the
linear-algebra checks may be carried out concurrently. -/
namespace TrackBatch.Forms
open ThreeSat Packet Radar Cascade TrackPower TrackMidpoint

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem finish {b : Band} {input : Limit.Inputs} {f : Nat}
    {r prices words : Nat → Nat} {xs : Parts}
    (hm : Packet.right.size = 91) (hf : b.f = (f:Int)) (hl : f < 1000000) (hs : b.s ≤ 10000)
    (hv : ∀ j < 91, Linear.val (Cascade.radii Packet.left Packet.right
        (TrackPower.Window.grid b input) b) j = (r j:Int))
    (hb : ∀ j, r j < 2^52)
    (hx : Scale.Groups r 0 b.s rearPackBlocks xs)
    (hw : Index.Segment (FormRow f b.s xs prices) 0 b.r words)
    (hp : TrackPower.Window.PricesOK (TrackPower.Window.view b (TrackPower.Window.shifts
        (TrackPower.Window.grid b input) b)).prices b.r b.s (fun i j => priceAt (prices i) j)) :
    TrackPower.Window.FormsOK (form b input) b.r (formAt words) := by
  have hz : Scale.Radii (Cascade.radii Packet.left Packet.right (TrackPower.Window.grid b input) b) r :=
    ⟨fun j _ => le_trans (hb j).le (by decide),hv⟩
  have he := Scale.packed (n:=b.s) (xs:=xs) hz rear_rep hx
  unfold form
  rw [hm]
  exact complete hf hl hs he hp hw

#print axioms TrackBatch.Forms.finish
end TrackBatch.Forms
