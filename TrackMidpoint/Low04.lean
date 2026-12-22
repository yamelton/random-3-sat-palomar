module
public import TrackMidpoint.Low04Rows
import all TrackMidpoint.Low04Rows
public meta import TrackMidpoint.Low04Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W04

theorem low04_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band04 input04) band04.r TrackBatch.Forms.form04) :
    lowCheck frontData left right (TrackPower.Window.grid band04 input04)
      band04 (TrackBatch.Forms.form band04 input04) = true :=
  Low.band (b:=band04) (X:=input04) (gap:=985000) (theta:=694975)
    (by decide) (by constructor <;> decide)
    TrackReference.W04.grid_ok ht
    Low.W04.side.ok Low.W04.tiles.ok Low.W04.factors.ok Low.W04.rows.ok
    Low.W04.test.valid

#print axioms low04_of
end TrackMidpoint
