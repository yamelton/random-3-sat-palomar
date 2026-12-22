module
public import TrackMidpoint.Low19Rows
import all TrackMidpoint.Low19Rows
public meta import TrackMidpoint.Low19Rows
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

run_cmd Lean.Elab.Command.liftCoreM <| GramPrefix.Generation.replay `TrackMidpoint.Low.W19

theorem low19_of
    (ht : TrackPower.Window.FormsOK (TrackBatch.Forms.form band19 input19) band19.r TrackBatch.Forms.form19) :
    lowCheck frontData left right (TrackPower.Window.grid band19 input19)
      band19 (TrackBatch.Forms.form band19 input19) = true :=
  Low.band (b:=band19) (X:=input19) (gap:=940000) (theta:=1544158)
    (by decide) (by constructor <;> decide)
    TrackReference.W19.grid_ok ht
    Low.W19.side.ok Low.W19.tiles.ok Low.W19.factors.ok Low.W19.rows.ok
    Low.W19.test.valid

#print axioms low19_of
end TrackMidpoint
