module
public import TrackMidpoint.Low13Rows
import all TrackMidpoint.Low13Rows
public meta import TrackMidpoint.Low13Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W13

theorem low13_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band13 input13) band13.r TrackBatch.Forms.form13) :
    lowCheck frontData left right (TrackPower.Window.grid band13 input13)
      band13 (TrackBatch.Forms.form band13 input13) = true :=
  Low.band (b:=band13) (X:=input13) (gap:=970000) (theta:=2442918)
    (by decide) (by constructor <;> decide)
    TrackReference.W13.grid_ok ht
    Low.W13.side.ok Low.W13.tiles.ok Low.W13.factors.ok Low.W13.rows.ok
    Low.W13.test.valid

#print axioms low13_of
end TrackMidpoint
