module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low13
import all TrackMidpoint.Low13
public import TrackBatch.Replay13
import all TrackBatch.Replay13
public import TrackGrams.HighPoint13
import all TrackGrams.HighPoint13
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form13_of {T : Array Linear.Big}
    (hp : PricesOK T band13.r band13.s (quoted TrackPower.W13.prices)) :
    FormsOK (formsFor band13 input13 T) band13.r form13 :=
  TrackStairLow.Forms.finish (b:=band13) (input:=input13) (f:=band13.f.toNat)
    (r:=TrackHigh.W13.rad) (prices:=TrackPower.W13.prices)
    (words:=form13.words) (xs:=form13.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W13.rad_eq TrackHigh.W13.rad_bound form13.parts.ok form13.words.ok hp
    (by decide +kernel)

theorem verified13 : Verified band13 input13 TrackPower.W13.prices := by
  intro T hp
  refine combine (b:=band13) (X:=input13) TrackHigh.W13.scales TrackHigh.W13.angle
    (TrackHigh.W13.high_cond hp) ?_
  exact TrackStairLow.band (b:=band13) (X:=input13) (gap:=970000) (theta:=2442918)
    (by decide) (by constructor <;> decide)
    TrackReference.W13.grid_ok (form13_of hp)
    Low.W13.side.ok Low.W13.tiles.ok Low.W13.factors.ok Low.W13.rows.ok
    Low.W13.test.valid

#print axioms form13_of
#print axioms verified13
end TrackStairLow
