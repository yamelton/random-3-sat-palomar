module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackMidpoint.Low04
import all TrackMidpoint.Low04
public import TrackBatch.Replay04
import all TrackBatch.Replay04
public import TrackGrams.HighPoint04
import all TrackGrams.HighPoint04
@[expose] public section


namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

theorem form04_of {T : Array Linear.Big}
    (hp : PricesOK T band04.r band04.s (quoted TrackPower.W04.prices)) :
    FormsOK (formsFor band04 input04 T) band04.r form04 :=
  TrackStairLow.Forms.finish (b:=band04) (input:=input04) (f:=band04.f.toNat)
    (r:=TrackHigh.W04.rad) (prices:=TrackPower.W04.prices)
    (words:=form04.words) (xs:=form04.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W04.rad_eq TrackHigh.W04.rad_bound form04.parts.ok form04.words.ok hp
    (by decide +kernel)

theorem verified04 : Verified band04 input04 TrackPower.W04.prices := by
  intro T hp
  refine combine (b:=band04) (X:=input04) TrackHigh.W04.scales TrackHigh.W04.angle
    (TrackHigh.W04.high_cond hp) ?_
  exact TrackStairLow.band (b:=band04) (X:=input04) (gap:=985000) (theta:=694975)
    (by decide) (by constructor <;> decide)
    TrackReference.W04.grid_ok (form04_of hp)
    Low.W04.side.ok Low.W04.tiles.ok Low.W04.factors.ok Low.W04.rows.ok
    Low.W04.test.valid

#print axioms form04_of
#print axioms verified04
end TrackStairLow
