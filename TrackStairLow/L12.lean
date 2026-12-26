module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low12
import all TrackMidpoint.Low12
public import TrackBatch.Replay12
import all TrackBatch.Replay12
public import TrackGrams.HighPoint12
import all TrackGrams.HighPoint12
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form12_of {T : Array Linear.Big}
    (hp : PricesOK T band12.r band12.s (quoted TrackPower.W12.prices)) :
    FormsOK (formsFor band12 input12 T) band12.r form12 :=
  TrackStairLow.Forms.finish (b:=band12) (input:=input12) (f:=band12.f.toNat)
    (r:=TrackHigh.W12.rad) (prices:=TrackPower.W12.prices)
    (words:=form12.words) (xs:=form12.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W12.rad_eq TrackHigh.W12.rad_bound form12.parts.ok form12.words.ok hp
    (by decide +kernel)

theorem verified12 : Verified band12 input12 TrackPower.W12.prices := by
  intro T hp
  refine combine (b:=band12) (X:=input12) TrackHigh.W12.scales TrackHigh.W12.angle
    (TrackHigh.W12.high_cond hp) ?_
  exact TrackStairLow.band (b:=band12) (X:=input12) (gap:=992000) (theta:=3160444)
    (by decide) (by constructor <;> decide)
    TrackReference.W12.grid_ok (form12_of hp)
    Low.W12.side.ok Low.W12.tiles.ok Low.W12.factors.ok Low.W12.rows.ok
    Low.W12.test.valid

#print axioms form12_of
#print axioms verified12
end TrackStairLow
