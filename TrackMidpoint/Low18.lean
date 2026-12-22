module
public import TrackMidpoint.Low18Rows
import all TrackMidpoint.Low18Rows
public meta import TrackMidpoint.Low18Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W18

theorem low18_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band18 input18) band18.r TrackBatch.Forms.form18) :
    lowCheck frontData left right (TrackPower.Window.grid band18 input18)
      band18 (TrackBatch.Forms.form band18 input18) = true :=
  Low.band (b:=band18) (X:=input18) (gap:=940000) (theta:=1528475)
    (by decide) (by constructor <;> decide)
    TrackReference.W18.grid_ok ht
    Low.W18.side.ok Low.W18.tiles.ok Low.W18.factors.ok Low.W18.rows.ok
    Low.W18.test.valid

#print axioms low18_of
end TrackMidpoint
