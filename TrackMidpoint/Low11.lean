module
public import TrackMidpoint.Low11Rows
import all TrackMidpoint.Low11Rows
public meta import TrackMidpoint.Low11Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W11

theorem low11_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band11 input11) band11.r TrackBatch.Forms.form11) :
    lowCheck frontData left right (TrackPower.Window.grid band11 input11)
      band11 (TrackBatch.Forms.form band11 input11) = true :=
  Low.band (b:=band11) (X:=input11) (gap:=992000) (theta:=3121827)
    (by decide) (by constructor <;> decide)
    TrackReference.W11.grid_ok ht
    Low.W11.side.ok Low.W11.tiles.ok Low.W11.factors.ok Low.W11.rows.ok
    Low.W11.test.valid

#print axioms low11_of
end TrackMidpoint
