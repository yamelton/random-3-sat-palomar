module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low10
import all TrackMidpoint.Low10
public import TrackBatch.Replay10
import all TrackBatch.Replay10
public import TrackGrams.HighPoint10
import all TrackGrams.HighPoint10
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form10_of {T : Array Linear.Big}
    (hp : PricesOK T band10.r band10.s (quoted TrackPower.W10.prices)) :
    FormsOK (formsFor band10 input10 T) band10.r form10 :=
  TrackStairLow.Forms.finish (b:=band10) (input:=input10) (f:=band10.f.toNat)
    (r:=TrackHigh.W10.rad) (prices:=TrackPower.W10.prices)
    (words:=form10.words) (xs:=form10.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W10.rad_eq TrackHigh.W10.rad_bound form10.parts.ok form10.words.ok hp
    (by decide +kernel)

theorem verified10 : Verified band10 input10 TrackPower.W10.prices := by
  intro T hp
  refine combine (b:=band10) (X:=input10) TrackHigh.W10.scales TrackHigh.W10.angle
    (TrackHigh.W10.high_cond hp) ?_
  exact TrackStairLow.band (b:=band10) (X:=input10) (gap:=992000) (theta:=3087681)
    (by decide) (by constructor <;> decide)
    TrackReference.W10.grid_ok (form10_of hp)
    Low.W10.side.ok Low.W10.tiles.ok Low.W10.factors.ok Low.W10.rows.ok
    Low.W10.test.valid

#print axioms form10_of
#print axioms verified10
end TrackStairLow
