module
public import TrackMidpoint.Low10Rows
import all TrackMidpoint.Low10Rows
public meta import TrackMidpoint.Low10Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W10

theorem low10_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band10 input10) band10.r TrackBatch.Forms.form10) :
    lowCheck frontData left right (TrackPower.Window.grid band10 input10)
      band10 (TrackBatch.Forms.form band10 input10) = true :=
  Low.band (b:=band10) (X:=input10) (gap:=992000) (theta:=3087681)
    (by decide) (by constructor <;> decide)
    TrackReference.W10.grid_ok ht
    Low.W10.side.ok Low.W10.tiles.ok Low.W10.factors.ok Low.W10.rows.ok
    Low.W10.test.valid

#print axioms low10_of
end TrackMidpoint
