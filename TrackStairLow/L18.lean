module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low18
import all TrackMidpoint.Low18
public import TrackBatch.Replay18
import all TrackBatch.Replay18
public import TrackGrams.HighPoint18
import all TrackGrams.HighPoint18
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form18_of {T : Array Linear.Big}
    (hp : PricesOK T band18.r band18.s (quoted TrackPower.W18.prices)) :
    FormsOK (formsFor band18 input18 T) band18.r form18 :=
  TrackStairLow.Forms.finish (b:=band18) (input:=input18) (f:=band18.f.toNat)
    (r:=TrackHigh.W18.rad) (prices:=TrackPower.W18.prices)
    (words:=form18.words) (xs:=form18.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W18.rad_eq TrackHigh.W18.rad_bound form18.parts.ok form18.words.ok hp
    (by decide +kernel)

theorem verified18 : Verified band18 input18 TrackPower.W18.prices := by
  intro T hp
  refine combine (b:=band18) (X:=input18) TrackHigh.W18.scales TrackHigh.W18.angle
    (TrackHigh.W18.high_cond hp) ?_
  exact TrackStairLow.band (b:=band18) (X:=input18) (gap:=940000) (theta:=1528475)
    (by decide) (by constructor <;> decide)
    TrackReference.W18.grid_ok (form18_of hp)
    Low.W18.side.ok Low.W18.tiles.ok Low.W18.factors.ok Low.W18.rows.ok
    Low.W18.test.valid

#print axioms form18_of
#print axioms verified18
end TrackStairLow
