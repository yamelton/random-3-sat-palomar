module
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
public import TrackGrams.FrameTable
import all TrackGrams.FrameTable
public meta import TrackGrams.FrameTable
@[expose] public section

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace TrackGrams.Accessibility

def bridge (n goal : Name) : CoreM Unit := do
  let some info := (← getEnv).toKernelEnv.find? n | throwError s!"Unknown name {n}"
  let old := mkConst n
  let f := mkConst (`TrackGrams.Accessible ++ n)
  let t := info.type
  let p := mkApp2 (mkConst `Eq.refl [.zero]) pickTy (pick 1)
  let h := mkApp6 (mkConst `congrArg [.zero,.succ .zero]) pickTy t (pick 0) (pick 1) f p
  let st ← IO.monoMsNow
  let eq := mkApp3 (mkConst `Eq [.succ .zero]) t (mkApp f (pick 0)) old
  addDecl (.thmDecl {name:=goal,levelParams:=[],type:=eq,value:=h})
  IO.println s!"Verified bridge to {n} in {(← IO.monoMsNow)-st} ms."

run_cmd Lean.Elab.Command.liftCoreM <| bridge `TrackGrams.fiveAccept `TrackGrams.fiveBridge

end TrackGrams.Accessibility
