module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low05
import all TrackMidpoint.Low05
public import TrackBatch.Replay05
import all TrackBatch.Replay05
public import TrackGrams.HighPoint05
import all TrackGrams.HighPoint05
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form05_of {T : Array Linear.Big}
    (hp : PricesOK T band05.r band05.s (quoted TrackPower.W05.prices)) :
    FormsOK (formsFor band05 input05 T) band05.r form05 :=
  TrackStairLow.Forms.finish (b:=band05) (input:=input05) (f:=band05.f.toNat)
    (r:=TrackHigh.W05.rad) (prices:=TrackPower.W05.prices)
    (words:=form05.words) (xs:=form05.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W05.rad_eq TrackHigh.W05.rad_bound form05.parts.ok form05.words.ok hp
    (by decide +kernel)

theorem verified05 : Verified band05 input05 TrackPower.W05.prices := by
  intro T hp
  refine combine (b:=band05) (X:=input05) TrackHigh.W05.scales TrackHigh.W05.angle
    (TrackHigh.W05.high_cond hp) ?_
  exact TrackStairLow.band (b:=band05) (X:=input05) (gap:=985000) (theta:=700069)
    (by decide) (by constructor <;> decide)
    TrackReference.W05.grid_ok (form05_of hp)
    Low.W05.side.ok Low.W05.tiles.ok Low.W05.factors.ok Low.W05.rows.ok
    Low.W05.test.valid

#print axioms form05_of
#print axioms verified05
end TrackStairLow
