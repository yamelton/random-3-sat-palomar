module
public import TrackMidpoint.Low03Rows
import all TrackMidpoint.Low03Rows
public meta import TrackMidpoint.Low03Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W03

theorem low03_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band03 input03) band03.r TrackBatch.Forms.form03) :
    lowCheck frontData left right (TrackPower.Window.grid band03 input03)
      band03 (TrackBatch.Forms.form band03 input03) = true :=
  Low.band (b:=band03) (X:=input03) (gap:=985000) (theta:=690723)
    (by decide) (by constructor <;> decide)
    TrackReference.W03.grid_ok ht
    Low.W03.side.ok Low.W03.tiles.ok Low.W03.factors.ok Low.W03.rows.ok
    Low.W03.test.valid

#print axioms low03_of
end TrackMidpoint
