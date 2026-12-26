module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low03
import all TrackMidpoint.Low03
public import TrackBatch.Replay03
import all TrackBatch.Replay03
public import TrackGrams.HighPoint03
import all TrackGrams.HighPoint03
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form03_of {T : Array Linear.Big}
    (hp : PricesOK T band03.r band03.s (quoted TrackPower.W03.prices)) :
    FormsOK (formsFor band03 input03 T) band03.r form03 :=
  TrackStairLow.Forms.finish (b:=band03) (input:=input03) (f:=band03.f.toNat)
    (r:=TrackHigh.W03.rad) (prices:=TrackPower.W03.prices)
    (words:=form03.words) (xs:=form03.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W03.rad_eq TrackHigh.W03.rad_bound form03.parts.ok form03.words.ok hp
    (by decide +kernel)

theorem verified03 : Verified band03 input03 TrackPower.W03.prices := by
  intro T hp
  refine combine (b:=band03) (X:=input03) TrackHigh.W03.scales TrackHigh.W03.angle
    (TrackHigh.W03.high_cond hp) ?_
  exact TrackStairLow.band (b:=band03) (X:=input03) (gap:=985000) (theta:=690723)
    (by decide) (by constructor <;> decide)
    TrackReference.W03.grid_ok (form03_of hp)
    Low.W03.side.ok Low.W03.tiles.ok Low.W03.factors.ok Low.W03.rows.ok
    Low.W03.test.valid

#print axioms form03_of
#print axioms verified03
end TrackStairLow
