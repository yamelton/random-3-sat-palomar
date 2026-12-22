module
public import TrackMidpoint.Low16Rows
import all TrackMidpoint.Low16Rows
public meta import TrackMidpoint.Low16Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W16

theorem low16_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band16 input16) band16.r TrackBatch.Forms.form16) :
    lowCheck frontData left right (TrackPower.Window.grid band16 input16)
      band16 (TrackBatch.Forms.form band16 input16) = true :=
  Low.band (b:=band16) (X:=input16) (gap:=970000) (theta:=1832883)
    (by decide) (by constructor <;> decide)
    TrackReference.W16.grid_ok ht
    Low.W16.side.ok Low.W16.tiles.ok Low.W16.factors.ok Low.W16.rows.ok
    Low.W16.test.valid

#print axioms low16_of
end TrackMidpoint
