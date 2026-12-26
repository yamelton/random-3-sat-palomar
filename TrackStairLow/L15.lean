module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low15
import all TrackMidpoint.Low15
public import TrackBatch.Replay15
import all TrackBatch.Replay15
public import TrackGrams.HighPoint15
import all TrackGrams.HighPoint15
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form15_of {T : Array Linear.Big}
    (hp : PricesOK T band15.r band15.s (quoted TrackPower.W15.prices)) :
    FormsOK (formsFor band15 input15 T) band15.r form15 :=
  TrackStairLow.Forms.finish (b:=band15) (input:=input15) (f:=band15.f.toNat)
    (r:=TrackHigh.W15.rad) (prices:=TrackPower.W15.prices)
    (words:=form15.words) (xs:=form15.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W15.rad_eq TrackHigh.W15.rad_bound form15.parts.ok form15.words.ok hp
    (by decide +kernel)

theorem verified15 : Verified band15 input15 TrackPower.W15.prices := by
  intro T hp
  refine combine (b:=band15) (X:=input15) TrackHigh.W15.scales TrackHigh.W15.angle
    (TrackHigh.W15.high_cond hp) ?_
  exact TrackStairLow.band (b:=band15) (X:=input15) (gap:=970000) (theta:=1816257)
    (by decide) (by constructor <;> decide)
    TrackReference.W15.grid_ok (form15_of hp)
    Low.W15.side.ok Low.W15.tiles.ok Low.W15.factors.ok Low.W15.rows.ok
    Low.W15.test.valid

#print axioms form15_of
#print axioms verified15
end TrackStairLow
