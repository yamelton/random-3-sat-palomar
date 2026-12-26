module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low09
import all TrackMidpoint.Low09
public import TrackBatch.Replay09
import all TrackBatch.Replay09
public import TrackGrams.HighPoint09
import all TrackGrams.HighPoint09
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form09_of {T : Array Linear.Big}
    (hp : PricesOK T band09.r band09.s (quoted TrackPower.W09.prices)) :
    FormsOK (formsFor band09 input09 T) band09.r form09 :=
  TrackStairLow.Forms.finish (b:=band09) (input:=input09) (f:=band09.f.toNat)
    (r:=TrackHigh.W09.rad) (prices:=TrackPower.W09.prices)
    (words:=form09.words) (xs:=form09.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W09.rad_eq TrackHigh.W09.rad_bound form09.parts.ok form09.words.ok hp
    (by decide +kernel)

theorem verified09 : Verified band09 input09 TrackPower.W09.prices := by
  intro T hp
  refine combine (b:=band09) (X:=input09) TrackHigh.W09.scales TrackHigh.W09.angle
    (TrackHigh.W09.high_cond hp) ?_
  exact TrackStairLow.band (b:=band09) (X:=input09) (gap:=992000) (theta:=2434533)
    (by decide) (by constructor <;> decide)
    TrackReference.W09.grid_ok (form09_of hp)
    Low.W09.side.ok Low.W09.tiles.ok Low.W09.factors.ok Low.W09.rows.ok
    Low.W09.test.valid

#print axioms form09_of
#print axioms verified09
end TrackStairLow
