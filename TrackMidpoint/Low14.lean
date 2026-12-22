module
public import TrackMidpoint.Low14Rows
import all TrackMidpoint.Low14Rows
public meta import TrackMidpoint.Low14Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W14

theorem low14_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band14 input14) band14.r TrackBatch.Forms.form14) :
    lowCheck frontData left right (TrackPower.Window.grid band14 input14)
      band14 (TrackBatch.Forms.form band14 input14) = true :=
  Low.band (b:=band14) (X:=input14) (gap:=970000) (theta:=2470634)
    (by decide) (by constructor <;> decide)
    TrackReference.W14.grid_ok ht
    Low.W14.side.ok Low.W14.tiles.ok Low.W14.factors.ok Low.W14.rows.ok
    Low.W14.test.valid

#print axioms low14_of
end TrackMidpoint
