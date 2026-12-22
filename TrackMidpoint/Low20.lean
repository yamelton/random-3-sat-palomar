module
public import TrackMidpoint.Low20Rows
import all TrackMidpoint.Low20Rows
public meta import TrackMidpoint.Low20Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W20

theorem low20_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band20 input20) band20.r TrackBatch.Forms.form20) :
    lowCheck frontData left right (TrackPower.Window.grid band20 input20)
      band20 (TrackBatch.Forms.form band20 input20) = true :=
  Low.band (b:=band20) (X:=input20) (gap:=940000) (theta:=1559526)
    (by decide) (by constructor <;> decide)
    TrackReference.W20.grid_ok ht
    Low.W20.side.ok Low.W20.tiles.ok Low.W20.factors.ok Low.W20.rows.ok
    Low.W20.test.valid

#print axioms low20_of
end TrackMidpoint
