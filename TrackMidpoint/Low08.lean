module
public import TrackMidpoint.Low08Rows
import all TrackMidpoint.Low08Rows
public meta import TrackMidpoint.Low08Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W08

theorem low08_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band08 input08) band08.r TrackBatch.Forms.form08) :
    lowCheck frontData left right (TrackPower.Window.grid band08 input08)
      band08 (TrackBatch.Forms.form band08 input08) = true :=
  Low.band (b:=band08) (X:=input08) (gap:=992000) (theta:=1614084)
    (by decide) (by constructor <;> decide)
    TrackReference.W08.grid_ok ht
    Low.W08.side.ok Low.W08.tiles.ok Low.W08.factors.ok Low.W08.rows.ok
    Low.W08.test.valid

#print axioms low08_of
end TrackMidpoint
