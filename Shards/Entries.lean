module
public import Shards.Bridge
import all Shards.Bridge
public import Joint.Table
import all Joint.Table
@[expose] public section


/-! Block-level certificates for the exact published grid check.
Each block is checked by conversion and all 80 are needed by finish.
No interval value or condition in entryOK is changed. -/

open Lean Conversion Conversion.WFConversion
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace K3Entries

def func := mkConst `Lifted.SPA.Global.Grid.entryOK
def table := mkApp (mkConst `K3Table.block) (mkApp func (pick 0))
def row (i : Nat) := Name.num `K3Entries.checked i

def prove (i : Nat) : CoreM Unit := do
  unless i < 80 do throwError "Block index out of range"
  let t ← IO.monoMsNow
  let block := mkApp table (mkRawNatLit i)
  addDecl (.thmDecl {name:=row i,levelParams:=[],type:=yes block,value:=reflTrue})
  IO.println s!"Grid block {i} checked in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

def finish : CoreM Unit := do
  let mut h := mkApp (mkConst `K3Table.init) table
  for i in [0:80] do
    h := mkApp4 (mkConst `K3Table.step) table (mkRawNatLit i) h (mkConst (row i))
  let original := mkApp (mkConst `K3Table.block) (mkConst `SPA.Global.Grid.entryOK)
  addDecl (.thmDecl {
    name:=`K3Table.checked, levelParams:=[],
    type:=mkApp2 (mkConst `K3Table.Checked) original (mkRawNatLit 80),
    value:=mkApp4 (mkConst `K3Table.transfer) func (pick 0) (pick 1) h})
  validate (← getEnv) `K3Table.checked

end K3Entries
