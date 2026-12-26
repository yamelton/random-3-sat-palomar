module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low17
import all TrackMidpoint.Low17
public import TrackBatch.Replay17
import all TrackBatch.Replay17
public import TrackGrams.HighPoint17
import all TrackGrams.HighPoint17
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form17_of {T : Array Linear.Big}
    (hp : PricesOK T band17.r band17.s (quoted TrackPower.W17.prices)) :
    FormsOK (formsFor band17 input17 T) band17.r form17 :=
  TrackStairLow.Forms.finish (b:=band17) (input:=input17) (f:=band17.f.toNat)
    (r:=TrackHigh.W17.rad) (prices:=TrackPower.W17.prices)
    (words:=form17.words) (xs:=form17.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W17.rad_eq TrackHigh.W17.rad_bound form17.parts.ok form17.words.ok hp
    (by decide +kernel)

theorem verified17 : Verified band17 input17 TrackPower.W17.prices := by
  intro T hp
  refine combine (b:=band17) (X:=input17) TrackHigh.W17.scales TrackHigh.W17.angle
    (TrackHigh.W17.high_cond hp) ?_
  exact TrackStairLow.band (b:=band17) (X:=input17) (gap:=940000) (theta:=1513567)
    (by decide) (by constructor <;> decide)
    TrackReference.W17.grid_ok (form17_of hp)
    Low.W17.side.ok Low.W17.tiles.ok Low.W17.factors.ok Low.W17.rows.ok
    Low.W17.test.valid

#print axioms form17_of
#print axioms verified17
end TrackStairLow
