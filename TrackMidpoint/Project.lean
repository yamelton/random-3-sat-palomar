module
public import TrackMidpoint.Merge
import all TrackMidpoint.Merge
public import TrackMidpoint.Unique
import all TrackMidpoint.Unique
public import TrackMidpoint.WeightTable
import all TrackMidpoint.WeightTable
@[expose] public section


/-! Compact projections of the published charts. The generated list is
checked directly against the verified flattening of the original beams. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Weights ThreeSat.Radar

theorem projected (A : Chart) (both : Bool) (rs : List Row) (xs : List Item)
    (h : A = chart both rs) (he : items (chart both rs) = xs) : items A = xs := by
  rw [h,he]

namespace Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def itemType := mkConst `TrackMidpoint.Item
def itemsType := ltype itemType
def header (rear : Bool) :=
  if rear then `TrackMidpoint.rearItems else `TrackMidpoint.frontItems
def relation (rear : Bool) :=
  if rear then `TrackMidpoint.rear_items else `TrackMidpoint.front_items

def itemExpr (x : Item) :=
  let key := mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Nat) (mkConst `Int)
    (mkRawNatLit x.key.1) (WeightTable.int x.key.2)
  mkApp2 (mkConst `TrackMidpoint.Item.mk) key (WeightTable.int x.wt)

def itemList (xs : Array Item) :=
  xs.foldr (fun x t => lcons itemType (itemExpr x) t) (lnil itemType)

def headers (rear : Bool) (s : String) : Array Item := Id.run do
  let n := count rear
  let b := s.toUTF8
  let mut out := #[]
  for i in [0:b.size / (8*stride n)] do
    let word (j : Nat) := Id.run do
      let mut v := 0
      for k in [0:8] do
        v := v*64 + b[8*(stride n*i+j)+k]!.toNat - 48
      return v
    let v := word 0
    let p : Key := (v / 4096, ((v % 4096 : Nat) : Int)-2048)
    let w := word 1
    out := out.push (Item.mk p w)
    if rear then out := out.push (Item.mk (reflect p) w)
  return out

def project (rear : Bool) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ss ← strings rear
  let xs := ss.flatMap (headers rear)
  declare (header rear) itemsType (itemList xs)
  let a := mkConst (chartName rear)
  let data := mkConst (header rear)
  let lhs := mkApp (mkConst `TrackMidpoint.items) a
  let proof := mkApp6 (mkConst `TrackMidpoint.projected) a (WeightTable.bool rear)
    (mkConst (table rear)) data (mkConst (equality rear)) (refl itemsType data)
  prove (relation rear) (eq itemsType lhs data) proof
  IO.println s!"{relation rear} checked {xs.size} keys and weights in {(← IO.monoMsNow)-t}ms"
  (← IO.getStdout).flush

end Build
end TrackMidpoint
