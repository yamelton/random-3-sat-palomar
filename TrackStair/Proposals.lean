module
public import TrackStair.Proof
import all TrackStair.Proof
public import TrackPower.TallyGen
import all TrackPower.TallyGen
public import TrackSlope.Fragments
import all TrackSlope.Fragments
@[expose] public section


/-! Propose the prefix aggregates from the existing complete fragments.
The subsequent row certificates prove the aggregates independently. -/

namespace TrackStair.Build
open Lean ThreeSat Cascade TrackPower TrackPower.Window TrackPower.Window.Gen
open TrackMidpoint TrackMidpoint.Build TrackBatch TrackSlope
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000


def bandID (id : String) := String.mk (id.toList.reverse.take 2).reverse

def root (id : String) := Name.str `TrackStair ("W" ++ id)
def widths (id : String) := Name.str `TrackPanelStair ("cuts" ++ id)
def full (id : String) := nameFor (bandID id) ++ `prices

def pieceName (id : String) (i : ℕ) : CoreM Name := do
  let name := Fragments.piece (root id) i
  if (← getEnv).contains name then return name
  return Fragments.piece (nameFor (bandID id)) i

partial def parts (n : ℕ) : Array ℕ :=
  if n ≤ Fragments.width then #[n]
  else
    let d := n / 40 * 20
    parts d ++ parts (n-d)

def prefixBag (q z n : ℕ) (lens : Array ℕ) : ℕ × Bag := Id.run do
  let mut w := 0
  let mut x := Bag.empty
  for i in [0:n] do
    let l := lens.getD i 0
    x := Bag.join w x (Fragments.take q z i w l)
    w := w+l
  return (w,x)

def proposals (id : String) (b : Band) (sizes : Array ℕ) : CoreM Unit := do
  let t ← IO.monoMsNow
  let orig := nameFor (bandID id)
  let name := root id
  let src ← loadBags orig b.r
  let lens := parts b.s
  let mut total := 0
  let mut xs := #[]
  for k in [0:b.r] do
    let some x := src[k]? | throwError "Incomplete input"
    let z ← readN (← pieceName id k)
    let target := sizes.getD (k/64) 0
    let mut w := 0
    let mut count := 0
    for a in lens do
      if w ≥ target then break
      w := w+a
      count := count+1
    let (n,a) := prefixBag x.q z count lens
    unless w==n && n==target && n%2==0 && n ≤ b.s do throwError "Bad cut at {k}"
    unless a.q == crop x.q n do throwError "Mismatched prefix at {k}"
    if n == b.s && !Gen.eqBag x a then throwError "Wrong full prefix"
    xs := xs.push a
    declarePoint name k a
    total := total+n
  let ty := mkConst ``Bag
  declare (name ++ `bags) (Index.Build.natTo ty) (branch ty (mkConst ∘ bagAt name) 0 b.r)
  let tally (f : Bag → Nat) := xs.foldl (fun s v => s+f v) 0
  let labels := fieldsFor name
  for x in #[tally Bag.vp,tally Bag.vn,tally Bag.a2,tally Bag.b2,tally Bag.e2], label in labels do
    declare label (mkConst ``Nat) (mkRawNatLit x)
  let args := #[mkRawNatLit b.r,mkConst (name ++ `bags)] ++ labels.map mkConst
  let bit := mkAppN (mkConst ``countFields) args
  prove (name ++ `counted) (eq (mkConst ``Bool) bit (mkConst ``Bool.true)) reflTrue
  IO.println s!"{name}: {total} retained cells in {b.r} rows, {(← IO.monoMsNow)-t}ms."
  (← IO.getStdout).flush

end TrackStair.Build
