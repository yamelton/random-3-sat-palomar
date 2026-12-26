module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low08
import all TrackMidpoint.Low08
public import TrackBatch.Replay08
import all TrackBatch.Replay08
public import TrackGrams.HighPoint08
import all TrackGrams.HighPoint08
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form08_of {T : Array Linear.Big}
    (hp : PricesOK T band08.r band08.s (quoted TrackPower.W08.prices)) :
    FormsOK (formsFor band08 input08 T) band08.r form08 :=
  TrackStairLow.Forms.finish (b:=band08) (input:=input08) (f:=band08.f.toNat)
    (r:=TrackHigh.W08.rad) (prices:=TrackPower.W08.prices)
    (words:=form08.words) (xs:=form08.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W08.rad_eq TrackHigh.W08.rad_bound form08.parts.ok form08.words.ok hp
    (by decide +kernel)

theorem verified08 : Verified band08 input08 TrackPower.W08.prices := by
  intro T hp
  refine combine (b:=band08) (X:=input08) TrackHigh.W08.scales TrackHigh.W08.angle
    (TrackHigh.W08.high_cond hp) ?_
  exact TrackStairLow.band (b:=band08) (X:=input08) (gap:=992000) (theta:=1614084)
    (by decide) (by constructor <;> decide)
    TrackReference.W08.grid_ok (form08_of hp)
    Low.W08.side.ok Low.W08.tiles.ok Low.W08.factors.ok Low.W08.rows.ok
    Low.W08.test.valid

#print axioms form08_of
#print axioms verified08
end TrackStairLow
