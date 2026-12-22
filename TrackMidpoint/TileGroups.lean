module
public import TrackMidpoint.LowOptimize
import all TrackMidpoint.LowOptimize
public import TrackMidpoint.LowDirect
import all TrackMidpoint.LowDirect
@[expose] public section


/-! Submit several neighboring tile equations in one conjunction so that
the identical weighted vectors can be reused during kernel checking. -/
namespace TrackMidpoint.Low.Groups
open Lean TrackBatch TrackPower.Dense Emit Optimize
set_option Elab.async false
set_option maxHeartbeats 0

/-- Optional progress log for long, single-threaded kernel checks. -/
private def report (start : Nat) (msg : String) : IO Unit := do
  let some file ← IO.getEnv "TRACK_MIDPOINT_TRACE" | return ()
  let now ← IO.monoMsNow
  IO.FS.withFile file .append fun f => f.putStrLn s!"{now-start}ms  {msg}"

def group (s : Session) (v : Array (Nat × Nat)) (first size : Nat) (log := false) :
    CoreM (Array Index.Build.Value) := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let #[r,M,T,sx] := s.pred.getAppArgs | throwError "expected a slice predicate"
  if size == 0 || first/21 != (first+size-1)/21 then throwError "invalid tile grouping"
  let target := programId s.name false (first/21)
  let mut entries := #[]
  let mut facts := #[]
  let mut lefts := #[]
  let mut body := mkConst ``True
  let mut proof := mkConst ``True.intro
  for p in [first:first+size] do
    let z := proposal s.A v s.sx (p%21)
    let name := Name.num (s.name ++ `tiles) p
    Build.declare name (mkConst ``Nat) (Build.tagged p z)
    let q := mkApp2 s.pred (mkRawNatLit p) (mkConst name)
    let h := mkApp9 (mkConst ``Direct.valid) r M T sx (mkRawNatLit p) (mkConst name)
      (mkConst target) (mkConst (target ++ `ok)) (Build.refl (mkConst ``Nat) (mkConst name))
    entries := entries.push (mkConst name)
    facts := facts.push q
    lefts := lefts.push body
    proof := mkApp4 (mkConst ``And.intro) body q proof h
    body := mkApp2 (mkConst ``And) body q
  let id := Name.num (s.name ++ `checked) first
  let tc ← IO.monoMsNow
  Build.prove id body proof
  let mut pr := mkConst id
  let mut out := #[]
  for k in [:size] do
    let i := size-1-k
    let h := mkApp3 (mkConst ``And.right) lefts[i]! facts[i]! pr
    out := out.push (⟨entries[i]!,h⟩ : Index.Build.Value)
    pr := mkApp3 (mkConst ``And.left) lefts[i]! facts[i]! pr
  if log then
    IO.println s!"{id} ×{size}: {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
    (← IO.getStdout).flush
  return out.reverse

def generateTiles (name : Name) (r : Nat) (t : Expr) (T : Array Nat) (width : Nat) : CoreM Unit := do
  let t₀ ← IO.monoMsNow
  if width == 0 || 21%width != 0 then throwError "invalid width"
  report t₀ s!"{name} loading {r} front rows"
  let A ← front r
  report t₀ "checking row sum"
  let s ← setup name A T t
  report t₀ "row sum checked"
  let mut xs := #[]
  for slot in [:25] do
    let v := part s.A s.T (slot/5) (slot%5)
    report t₀ s!"specializing program {slot+1}/25"
    prepare s v slot false
    report t₀ s!"program {slot+1}/25 checked"
    for d in [:21/width] do
      let p := slot*21+d*width
      xs := xs ++ (← group s v p width (p ≤ width || (d+1)*width == 21))
      report t₀ s!"{xs.size}/525 tiles checked"
    IO.println s!"{name} checked {xs.size}/525 tiles in {(← IO.monoMsNow)-t₀}ms"
    (← IO.getStdout).flush
  let _ ← Index.Build.table (name ++ `tiles) (mkConst ``Nat) s.pred xs
  report t₀ "tile table checked"

end TrackMidpoint.Low.Groups
