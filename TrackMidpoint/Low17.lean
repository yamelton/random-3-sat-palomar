module
public import TrackMidpoint.Low17Rows
import all TrackMidpoint.Low17Rows
public meta import TrackMidpoint.Low17Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W17

theorem low17_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band17 input17) band17.r TrackBatch.Forms.form17) :
    lowCheck frontData left right (TrackPower.Window.grid band17 input17)
      band17 (TrackBatch.Forms.form band17 input17) = true :=
  Low.band (b:=band17) (X:=input17) (gap:=940000) (theta:=1513567)
    (by decide) (by constructor <;> decide)
    TrackReference.W17.grid_ok ht
    Low.W17.side.ok Low.W17.tiles.ok Low.W17.factors.ok Low.W17.rows.ok
    Low.W17.test.valid

#print axioms low17_of
end TrackMidpoint
