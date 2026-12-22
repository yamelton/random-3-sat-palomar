module
public import TrackMidpoint.Low05Rows
import all TrackMidpoint.Low05Rows
public meta import TrackMidpoint.Low05Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W05

theorem low05_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band05 input05) band05.r TrackBatch.Forms.form05) :
    lowCheck frontData left right (TrackPower.Window.grid band05 input05)
      band05 (TrackBatch.Forms.form band05 input05) = true :=
  Low.band (b:=band05) (X:=input05) (gap:=985000) (theta:=700069)
    (by decide) (by constructor <;> decide)
    TrackReference.W05.grid_ok ht
    Low.W05.side.ok Low.W05.tiles.ok Low.W05.factors.ok Low.W05.rows.ok
    Low.W05.test.valid

#print axioms low05_of
end TrackMidpoint
