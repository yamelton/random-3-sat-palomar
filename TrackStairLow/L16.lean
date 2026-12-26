module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low16
import all TrackMidpoint.Low16
public import TrackBatch.Replay16
import all TrackBatch.Replay16
public import TrackGrams.HighPoint16
import all TrackGrams.HighPoint16
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form16_of {T : Array Linear.Big}
    (hp : PricesOK T band16.r band16.s (quoted TrackPower.W16.prices)) :
    FormsOK (formsFor band16 input16 T) band16.r form16 :=
  TrackStairLow.Forms.finish (b:=band16) (input:=input16) (f:=band16.f.toNat)
    (r:=TrackHigh.W16.rad) (prices:=TrackPower.W16.prices)
    (words:=form16.words) (xs:=form16.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W16.rad_eq TrackHigh.W16.rad_bound form16.parts.ok form16.words.ok hp
    (by decide +kernel)

theorem verified16 : Verified band16 input16 TrackPower.W16.prices := by
  intro T hp
  refine combine (b:=band16) (X:=input16) TrackHigh.W16.scales TrackHigh.W16.angle
    (TrackHigh.W16.high_cond hp) ?_
  exact TrackStairLow.band (b:=band16) (X:=input16) (gap:=970000) (theta:=1832883)
    (by decide) (by constructor <;> decide)
    TrackReference.W16.grid_ok (form16_of hp)
    Low.W16.side.ok Low.W16.tiles.ok Low.W16.factors.ok Low.W16.rows.ok
    Low.W16.test.valid

#print axioms form16_of
#print axioms verified16
end TrackStairLow
