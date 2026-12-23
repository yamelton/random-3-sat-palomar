module
public import Shards.Bridge
import all Shards.Bridge
public import Shards.DecisionBridge
import all Shards.DecisionBridge
@[expose] public section


/-! Accept a certificate only through a proof of the original closed
equality, followed by an axiom check. -/
open Lean Conversion
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace K3Shards

def viaDecision (i : Nat) (expected : String) (certificate : Name) : CoreM Unit := do
  let some n := (← index).lookup i | throwError "Invalid shard {i}"
  unless Isolate.releaseName n == expected do throwError "Unexpected test {n}"
  let t ← IO.monoMsNow
  let .thmInfo pr ← getConstInfo certificate | throwError "Expected theorem {certificate}"
  unless pr.levelParams.isEmpty do throwError "Unexpected universe parameters"
  addDecl (.thmDecl {
    name:=key i, levelParams:=[], type:=yes (mkConst n), value:=mkApp (mkConst (Name.num `K3Shards.TestBridge i)) (mkConst certificate)})
  validate (← getEnv) (key i)
  IO.println s!"Verified {i} {n} in {(← IO.monoMsNow) - t} ms"

end K3Shards
