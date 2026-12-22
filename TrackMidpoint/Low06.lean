module
public import TrackMidpoint.Low06Rows
import all TrackMidpoint.Low06Rows
public meta import TrackMidpoint.Low06Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W06

theorem low06_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band06 input06) band06.r TrackBatch.Forms.form06) :
    lowCheck frontData left right (TrackPower.Window.grid band06 input06)
      band06 (TrackBatch.Forms.form band06 input06) = true :=
  Low.band (b:=band06) (X:=input06) (gap:=992000) (theta:=945595)
    (by decide) (by constructor <;> decide)
    TrackReference.W06.grid_ok ht
    Low.W06.side.ok Low.W06.tiles.ok Low.W06.factors.ok Low.W06.rows.ok
    Low.W06.test.valid

#print axioms low06_of
end TrackMidpoint
