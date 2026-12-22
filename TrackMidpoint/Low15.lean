module
public import TrackMidpoint.Low15Rows
import all TrackMidpoint.Low15Rows
public meta import TrackMidpoint.Low15Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W15

theorem low15_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band15 input15) band15.r TrackBatch.Forms.form15) :
    lowCheck frontData left right (TrackPower.Window.grid band15 input15)
      band15 (TrackBatch.Forms.form band15 input15) = true :=
  Low.band (b:=band15) (X:=input15) (gap:=970000) (theta:=1816257)
    (by decide) (by constructor <;> decide)
    TrackReference.W15.grid_ok ht
    Low.W15.side.ok Low.W15.tiles.ok Low.W15.factors.ok Low.W15.rows.ok
    Low.W15.test.valid

#print axioms low15_of
end TrackMidpoint
