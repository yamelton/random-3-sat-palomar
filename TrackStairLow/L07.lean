module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low07
import all TrackMidpoint.Low07
public import TrackBatch.Replay07
import all TrackBatch.Replay07
public import TrackGrams.HighPoint07
import all TrackGrams.HighPoint07
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form07_of {T : Array Linear.Big}
    (hp : PricesOK T band07.r band07.s (quoted TrackPower.W07.prices)) :
    FormsOK (formsFor band07 input07 T) band07.r form07 :=
  TrackStairLow.Forms.finish (b:=band07) (input:=input07) (f:=band07.f.toNat)
    (r:=TrackHigh.W07.rad) (prices:=TrackPower.W07.prices)
    (words:=form07.words) (xs:=form07.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W07.rad_eq TrackHigh.W07.rad_bound form07.parts.ok form07.words.ok hp
    (by decide +kernel)

theorem verified07 : Verified band07 input07 TrackPower.W07.prices := by
  intro T hp
  refine combine (b:=band07) (X:=input07) TrackHigh.W07.scales TrackHigh.W07.angle
    (TrackHigh.W07.high_cond hp) ?_
  exact TrackStairLow.band (b:=band07) (X:=input07) (gap:=992000) (theta:=955601)
    (by decide) (by constructor <;> decide)
    TrackReference.W07.grid_ok (form07_of hp)
    Low.W07.side.ok Low.W07.tiles.ok Low.W07.factors.ok Low.W07.rows.ok
    Low.W07.test.valid

#print axioms form07_of
#print axioms verified07
end TrackStairLow
