module
public import TrackQuadrature.Replay
import all TrackQuadrature.Replay
@[expose] public section


/-! Recover numerical hints from the stored literal lists. Incorrect
decoding can only invalidate subsequent definitional equality checks. -/
namespace TrackQuadrature.Kernel
open Lean
set_option maxHeartbeats 0

def asN (e : Expr) : CoreM ℕ := do
  let some x := e.rawNatLit? | throwError "expected a natural literal"
  return x

def asD (e : Expr) : CoreM D := do
  let v := e.getAppArgs
  return ⟨←asN v[0]!,←asN v[1]!⟩

def asA (e : Expr) : CoreM A := do
  let v := e.getAppArgs
  return ⟨←asD v[0]!,←asD v[1]!⟩

def asB (e : Expr) : CoreM B := do
  let v := e.getAppArgs
  return ⟨←asN v[0]!,←asN v[1]!⟩

partial def asList (e : Expr) : CoreM (List Expr) := do
  if e.isAppOf ``List.nil then return []
  unless e.isAppOf ``List.cons do throwError "expected a list literal"
  let v := e.getAppArgs
  return v[1]! :: (←asList v[2]!)

def asPacket (e : Expr) : CoreM Packet := do
  let v := e.getAppArgs
  let ws ← (←asList v[3]!).mapM asB
  return ⟨v[0]!.isConstOf ``Bool.true,←asA v[1]!,←asB v[2]!,ws⟩

def asDef (name : Name) : CoreM Expr := do
  let .defnInfo d ← getConstInfo name | throwError "expected a definition for {name}"
  return d.value

def readPacketData (ns : Name) : CoreM (List Packet) := do
  let es ← asList (←asDef (ns ++ `complete.merged))
  es.mapM asPacket

def logMessage (msg : String) : CoreM Unit := do
  IO.println msg
  if (← IO.getEnv "K3QUAD_TRACE") == some "1" then
    IO.FS.withFile "logs/replay-progress.log" .append fun out => out.putStrLn msg
  (← IO.getStdout).flush

end TrackQuadrature.Kernel
