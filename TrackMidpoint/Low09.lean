module
public import TrackMidpoint.Low09Rows
import all TrackMidpoint.Low09Rows
public meta import TrackMidpoint.Low09Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W09

theorem low09_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band09 input09) band09.r TrackBatch.Forms.form09) :
    lowCheck frontData left right (TrackPower.Window.grid band09 input09)
      band09 (TrackBatch.Forms.form band09 input09) = true :=
  Low.band (b:=band09) (X:=input09) (gap:=992000) (theta:=2434533)
    (by decide) (by constructor <;> decide)
    TrackReference.W09.grid_ok ht
    Low.W09.side.ok Low.W09.tiles.ok Low.W09.factors.ok Low.W09.rows.ok
    Low.W09.test.valid

#print axioms low09_of
end TrackMidpoint
