module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low14
import all TrackMidpoint.Low14
public import TrackBatch.Replay14
import all TrackBatch.Replay14
public import TrackGrams.HighPoint14
import all TrackGrams.HighPoint14
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form14_of {T : Array Linear.Big}
    (hp : PricesOK T band14.r band14.s (quoted TrackPower.W14.prices)) :
    FormsOK (formsFor band14 input14 T) band14.r form14 :=
  TrackStairLow.Forms.finish (b:=band14) (input:=input14) (f:=band14.f.toNat)
    (r:=TrackHigh.W14.rad) (prices:=TrackPower.W14.prices)
    (words:=form14.words) (xs:=form14.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W14.rad_eq TrackHigh.W14.rad_bound form14.parts.ok form14.words.ok hp
    (by decide +kernel)

theorem verified14 : Verified band14 input14 TrackPower.W14.prices := by
  intro T hp
  refine combine (b:=band14) (X:=input14) TrackHigh.W14.scales TrackHigh.W14.angle
    (TrackHigh.W14.high_cond hp) ?_
  exact TrackStairLow.band (b:=band14) (X:=input14) (gap:=970000) (theta:=2470634)
    (by decide) (by constructor <;> decide)
    TrackReference.W14.grid_ok (form14_of hp)
    Low.W14.side.ok Low.W14.tiles.ok Low.W14.factors.ok Low.W14.rows.ok
    Low.W14.test.valid

#print axioms form14_of
#print axioms verified14
end TrackStairLow
