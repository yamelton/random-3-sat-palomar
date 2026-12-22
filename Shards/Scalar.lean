module
public import Shards.Bridge
import all Shards.Bridge
@[expose] public section


/-! Prove a short auxiliary Boolean using the already prepared
definitions. The only consumers are lemmas connecting that Boolean
back to the unmodified test in the checker. -/
open Lean Conversion Conversion.WFConversion

namespace K3Shards

def scalar (name goal : Name) : CoreM Unit := do
  let env ← getEnv
  let mut done : NameMap Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod != `KernelReduction && mod != `Shards.Prepare then continue
    for ci in data.constants do
      if (`Lifted).isPrefixOf ci.name then
        done := done.insert (ci.name.replacePrefix `Lifted .anonymous) ci.name
  let t ← IO.monoMsNow
  let (_,s) ← (WFConversion.prove name).run {env,done}
  for d in s.generated do addDecl d
  addDecl (.thmDecl {
    name:=goal,levelParams:=[],type:=yes (mkConst name),
    value:=mkConst (target name)})
  validate (← getEnv) goal
  IO.println s!"Scalar {name} proved in {(← IO.monoMsNow)-t} ms."

end K3Shards
