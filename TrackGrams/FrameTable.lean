module
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
public import TrackGrams.Lift
import all TrackGrams.Lift
public meta import TrackGrams.Lift
@[expose] public section


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

namespace TrackGrams.FrameTable
open Lean

def expr (r : Frame) : Expr :=
  mkAppN (mkConst `TrackGrams.Frame.mk)
    ([r.high,r.low,r.tail,r.error,r.active,r.dim,r.sLo,r.sHi,r.tLo,r.tHi,r.rLo,r.rHi].toArray.map mkRawNatLit)

def fivePlan : Table.Plan :=
  ⟨`TrackGrams.FiveFrames,mkConst `TrackGrams.Frame, Accessibility.reduced `TrackGrams.fiveAccept⟩

def proposal (task : Nat → Task) (i : Nat) : CoreM Expr := do
  let u := task i
  let v := proposeFrame u
  unless frameAccept u v do
    throwError s!"Frame proposal fails at {i}"
  return expr v

run_cmd Lean.Elab.Command.liftCoreM <| Accessibility.extend [`TrackGrams.fiveAccept, `SPA.Global.modeGram, `SPA.Global.modeAverages,
    `SPA.Global.modeWeights, `SPA.Global.leastPivot, `SPA.Global.boundsGroup,
    `SPA.Global.panelFamily]


end TrackGrams.FrameTable
