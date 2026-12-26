module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low19
import all TrackMidpoint.Low19
public import TrackBatch.Replay19
import all TrackBatch.Replay19
public import TrackGrams.HighPoint19
import all TrackGrams.HighPoint19
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form19_of {T : Array Linear.Big}
    (hp : PricesOK T band19.r band19.s (quoted TrackPower.W19.prices)) :
    FormsOK (formsFor band19 input19 T) band19.r form19 :=
  TrackStairLow.Forms.finish (b:=band19) (input:=input19) (f:=band19.f.toNat)
    (r:=TrackHigh.W19.rad) (prices:=TrackPower.W19.prices)
    (words:=form19.words) (xs:=form19.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W19.rad_eq TrackHigh.W19.rad_bound form19.parts.ok form19.words.ok hp
    (by decide +kernel)

theorem verified19 : Verified band19 input19 TrackPower.W19.prices := by
  intro T hp
  refine combine (b:=band19) (X:=input19) TrackHigh.W19.scales TrackHigh.W19.angle
    (TrackHigh.W19.high_cond hp) ?_
  exact TrackStairLow.band (b:=band19) (X:=input19) (gap:=940000) (theta:=1544158)
    (by decide) (by constructor <;> decide)
    TrackReference.W19.grid_ok (form19_of hp)
    Low.W19.side.ok Low.W19.tiles.ok Low.W19.factors.ok Low.W19.rows.ok
    Low.W19.test.valid

#print axioms form19_of
#print axioms verified19
end TrackStairLow
