module
public import TrackMidpoint.Low12Rows
import all TrackMidpoint.Low12Rows
public meta import TrackMidpoint.Low12Rows
public import TrackMidpoint.LowCompletion
import all TrackMidpoint.LowCompletion
public meta import TrackMidpoint.LowCompletion
public import TrackMidpoint.GramGenerate
import all TrackMidpoint.GramGenerate
public meta import TrackMidpoint.GramGenerate
@[expose] public section


namespace TrackMidpoint
open ThreeSat Packet Radar Cascade ThreeSat.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W12

theorem low12_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band12 input12) band12.r TrackBatch.Forms.form12) :
    lowCheck frontData left right (TrackPower.Window.grid band12 input12)
      band12 (TrackBatch.Forms.form band12 input12) = true :=
  Low.band (b:=band12) (X:=input12) (gap:=992000) (theta:=3160444)
    (by decide) (by constructor <;> decide)
    TrackReference.W12.grid_ok ht
    Low.W12.side.ok Low.W12.tiles.ok Low.W12.factors.ok Low.W12.rows.ok
    Low.W12.test.valid

#print axioms low12_of
end TrackMidpoint
