module
public import TrackMidpoint.Build
import all TrackMidpoint.Build
@[expose] public section


namespace TrackMidpoint

theorem lengths_all {n : Nat} {ss : List String} {rest : List (List Row)}
    (h : Blocks n ss rest) : rest.flatten.all (Row.valid n) = true := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons,List.all_append,h.2.2,ih]; rfl

namespace Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def groups (rear : Bool) :=
  if rear then `TrackMidpoint.rearBlocks else `TrackMidpoint.frontBlocks
def table (rear : Bool) :=
  if rear then `TrackMidpoint.rearRows else `TrackMidpoint.frontRows
def encoding (rear : Bool) :=
  if rear then `TrackMidpoint.rear_encoding else `TrackMidpoint.front_encoding
def validity (rear : Bool) :=
  if rear then `TrackMidpoint.rear_valid else `TrackMidpoint.front_valid
def equality (rear : Bool) :=
  if rear then `TrackMidpoint.rear_eq else `TrackMidpoint.front_eq

def finish (rear : Bool) : CoreM Unit := do
  let ss ← strings rear
  let n := mkRawNatLit (count rear)
  let both := mkConst (if rear then `Bool.true else `Bool.false)
  let mut h := mkApp (mkConst `TrackMidpoint.Blocks.nil) n
  let mut texts := lnil (mkConst `String)
  let mut parts := lnil rowsTy
  for k in [0:ss.size] do
    let i := ss.size-1-k
    let s := mkStrLit ss[i]!
    let r := mkConst (oneBlock rear i)
    h := mkApp7 (mkConst `TrackMidpoint.Blocks.cons) n s r texts parts
      (mkConst (certificate rear i)) h
    texts := lcons (mkConst `String) s texts
    parts := lcons rowsTy r parts
  declare (groups rear) (ltype rowsTy) parts
  let blocks := mkConst (groups rear)
  declare (table rear) rowsTy (mkApp2 (mkConst `List.flatten [.zero]) rowTy blocks)
  let rs := mkConst (table rear)
  prove (encoding rear) (mkApp3 (mkConst `TrackMidpoint.Blocks) n texts blocks) h
  let certificate := mkConst (encoding rear)
  let valid := mkApp3 (mkConst `List.all [.zero]) rowTy rs (mkApp (mkConst `TrackMidpoint.Row.valid) n)
  prove (validity rear) (eq (mkConst `Bool) valid (mkConst `Bool.true))
    (mkApp4 (mkConst `TrackMidpoint.lengths_all) n texts blocks certificate)
  let data := mkApp2 (mkConst `List.toArray [.zero]) (mkConst `String) texts
  let rhs := mkApp2 (mkConst `TrackMidpoint.chart) both rs
  prove (equality rear) (eq (mkConst `ThreeSat.Radar.Chart) (mkConst (chartName rear)) rhs)
    (mkApp5 (mkConst `TrackMidpoint.assemble_eq) n both data blocks certificate)

end Build
end TrackMidpoint
