module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low11
import all TrackMidpoint.Low11
public import TrackBatch.Replay11
import all TrackBatch.Replay11
public import TrackGrams.HighPoint11
import all TrackGrams.HighPoint11
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form11_of {T : Array Linear.Big}
    (hp : PricesOK T band11.r band11.s (quoted TrackPower.W11.prices)) :
    FormsOK (formsFor band11 input11 T) band11.r form11 :=
  TrackStairLow.Forms.finish (b:=band11) (input:=input11) (f:=band11.f.toNat)
    (r:=TrackHigh.W11.rad) (prices:=TrackPower.W11.prices)
    (words:=form11.words) (xs:=form11.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W11.rad_eq TrackHigh.W11.rad_bound form11.parts.ok form11.words.ok hp
    (by decide +kernel)

theorem verified11 : Verified band11 input11 TrackPower.W11.prices := by
  intro T hp
  refine combine (b:=band11) (X:=input11) TrackHigh.W11.scales TrackHigh.W11.angle
    (TrackHigh.W11.high_cond hp) ?_
  exact TrackStairLow.band (b:=band11) (X:=input11) (gap:=992000) (theta:=3121827)
    (by decide) (by constructor <;> decide)
    TrackReference.W11.grid_ok (form11_of hp)
    Low.W11.side.ok Low.W11.tiles.ok Low.W11.factors.ok Low.W11.rows.ok
    Low.W11.test.valid

#print axioms form11_of
#print axioms verified11
end TrackStairLow
