module
public import TrackMidpoint.Low07Rows
import all TrackMidpoint.Low07Rows
public meta import TrackMidpoint.Low07Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W07

theorem low07_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band07 input07) band07.r TrackBatch.Forms.form07) :
    lowCheck frontData left right (TrackPower.Window.grid band07 input07)
      band07 (TrackBatch.Forms.form band07 input07) = true :=
  Low.band (b:=band07) (X:=input07) (gap:=992000) (theta:=955601)
    (by decide) (by constructor <;> decide)
    TrackReference.W07.grid_ok ht
    Low.W07.side.ok Low.W07.tiles.ok Low.W07.factors.ok Low.W07.rows.ok
    Low.W07.test.valid

#print axioms low07_of
end TrackMidpoint
