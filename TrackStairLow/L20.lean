module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low20
import all TrackMidpoint.Low20
public import TrackBatch.Replay20
import all TrackBatch.Replay20
public import TrackGrams.HighPoint20
import all TrackGrams.HighPoint20
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form20_of {T : Array Linear.Big}
    (hp : PricesOK T band20.r band20.s (quoted TrackPower.W20.prices)) :
    FormsOK (formsFor band20 input20 T) band20.r form20 :=
  TrackStairLow.Forms.finish (b:=band20) (input:=input20) (f:=band20.f.toNat)
    (r:=TrackHigh.W20.rad) (prices:=TrackPower.W20.prices)
    (words:=form20.words) (xs:=form20.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W20.rad_eq TrackHigh.W20.rad_bound form20.parts.ok form20.words.ok hp
    (by decide +kernel)

theorem verified20 : Verified band20 input20 TrackPower.W20.prices := by
  intro T hp
  refine combine (b:=band20) (X:=input20) TrackHigh.W20.scales TrackHigh.W20.angle
    (TrackHigh.W20.high_cond hp) ?_
  exact TrackStairLow.band (b:=band20) (X:=input20) (gap:=940000) (theta:=1559526)
    (by decide) (by constructor <;> decide)
    TrackReference.W20.grid_ok (form20_of hp)
    Low.W20.side.ok Low.W20.tiles.ok Low.W20.factors.ok Low.W20.rows.ok
    Low.W20.test.valid

#print axioms form20_of
#print axioms verified20
end TrackStairLow
