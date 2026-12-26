module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint09
import all TrackStair.ZPoint09
public meta import TrackStair.ZPoint09
public import TrackPower.Read09
import all TrackPower.Read09
public meta import TrackPower.Read09
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackBatch.Replay09
import all TrackBatch.Replay09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

/-! One row from each distinct cut, including an empty prefix. -/
run_cmd Lean.Elab.Command.liftCoreM do
  for i in [0,64,192,256,640,829] do
    TrackStair.Build.checkRows "Z09" ThreeSat.Window.band09 #[1100,660,660,440,220,220,220,220,220,220,0,0,0] i 1

namespace PortTests.Sparse
open ThreeSat Packet Radar Cascade TrackPower.Window ThreeSat.Window TrackStair
open TrackBatch.Forms TrackMidpoint TrackStairLow

theorem form09_of {T : Array Linear.Big}
    (hp : PricesOK T band09.r band09.s (quoted TrackPower.W09.prices)) :
    FormsOK (formsFor band09 input09 T) band09.r form09 :=
  TrackStairLow.Forms.finish (b:=band09) (input:=input09) (f:=band09.f.toNat)
    (r:=TrackHigh.W09.rad) (prices:=TrackPower.W09.prices)
    (words:=form09.words) (xs:=form09.parts)
    TrackHigh.right_size (by decide +kernel) (by decide +kernel) (by decide +kernel)
    TrackHigh.W09.rad_eq TrackHigh.W09.rad_bound form09.parts.ok form09.words.ok hp
    (by decide +kernel)

#print axioms form09_of
end PortTests.Sparse
