module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low06
import all TrackMidpoint.Low06
public import TrackBatch.Replay06
import all TrackBatch.Replay06
public import TrackGrams.HighPoint06
import all TrackGrams.HighPoint06
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form06_of {T : Array Linear.Big}
    (hp : PricesOK T band06.r band06.s (quoted TrackPower.W06.prices)) :
    FormsOK (formsFor band06 input06 T) band06.r form06 :=
  TrackStairLow.Forms.finish (b:=band06) (input:=input06) (f:=band06.f.toNat)
    (r:=TrackHigh.W06.rad) (prices:=TrackPower.W06.prices)
    (words:=form06.words) (xs:=form06.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W06.rad_eq TrackHigh.W06.rad_bound form06.parts.ok form06.words.ok hp
    (by decide +kernel)

theorem verified06 : Verified band06 input06 TrackPower.W06.prices := by
  intro T hp
  refine combine (b:=band06) (X:=input06) TrackHigh.W06.scales TrackHigh.W06.angle
    (TrackHigh.W06.high_cond hp) ?_
  exact TrackStairLow.band (b:=band06) (X:=input06) (gap:=992000) (theta:=945595)
    (by decide) (by constructor <;> decide)
    TrackReference.W06.grid_ok (form06_of hp)
    Low.W06.side.ok Low.W06.tiles.ok Low.W06.factors.ok Low.W06.rows.ok
    Low.W06.test.valid

#print axioms form06_of
#print axioms verified06
end TrackStairLow
