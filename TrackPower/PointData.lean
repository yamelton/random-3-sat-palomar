module
public import TrackPower.Inlet
import all TrackPower.Inlet
public import TrackPower.PairProposal
import all TrackPower.PairProposal
public import TrackReference.WindowEnd
import all TrackReference.WindowEnd
public import TrackMidpoint.FrontPacked
import all TrackMidpoint.FrontPacked
public import TrackMidpoint.RearPacked
import all TrackMidpoint.RearPacked
public import TrackSlope.Roofs
import all TrackSlope.Roofs
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Proposals are separate from the proof of correctness. Later
operations on the price arrays can run concurrently with the checks
of the underlying cells. Every row will have to pass verified. -/
namespace TrackPower.Window.Gen
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackBatch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def nameFor (id : String) := Name.str `TrackPower ("W" ++ id)
def refFor (id : String) := Name.str `TrackReference ("W" ++ id)
def topFor (id : String) := Name.str `TrackSlope ("roof" ++ id)
def axis (id : String) := mkConst (Name.str `ThreeSat.Window ("band" ++ id))
def phaseFor (id : String) :=
  let b := axis id
  let X := mkConst (Name.str `ThreeSat.Window ("input" ++ id))
  mkApp2 (mkConst ``shifts) (mkApp2 (mkConst ``grid) b X) b

structure FromBand where
  cols : Array Radix.Data
  base : Nat
  top : Nat
  rows : Array PackedBeam

def fromBand (id : String) (n : ℕ) : CoreM FromBand := do
  let cols ← TrackReference.Windows.Build.loadColumns (refFor id ++ `columns)
  unless cols.size == 91 do throwError "Incomplete window column data"
  let base ← readN `TrackSlope.roofBase
  let top ← readN (topFor id)
  let mut rows := #[]
  for k in [0:(n+99)/100] do rows := rows ++ (← loadRows false k)
  return ⟨cols,base,top,rows⟩

def rowArgs (d : FromBand) (b : Band) (k : ℕ) : CoreM (Duet × Mode) := do
  let some p := d.rows[k]? | throwError "Missing front beam {k}"
  let a := feedData d.cols p
  return (a,mode b d.base d.top p a)

def bagAt (name : Name) (k : ℕ) := Name.num (name ++ `bags) k

def declarePoint (name : Name) (k : ℕ) (x : Bag) : CoreM Unit := do
  unless x.bad == 0 do throwError "Guard failed at {name} row {k}"
  let price := Name.num (name ++ `prices) k
  declare price (mkConst ``Nat) (mkRawNatLit x.q)
  let fields := (valueExpr x).getAppArgs
  declare (bagAt name k) (mkConst ``Bag) (mkAppN (mkConst ``Bag.mk) (fields.set! 0 (mkConst price)))

partial def branch (ty : Expr) (get : Nat → Expr) (start n : ℕ) : Expr :=
  if n ≤ 1 then mkApp2 (mkConst ``Index.fixed) ty (get start)
  else
    let m := n/2
    mkApp4 (mkConst ``Index.branch) ty (mkRawNatLit (start+m))
      (branch ty get start m) (branch ty get (start+m) (n-m))

def priceExpr (f : Expr) :=
  mkLambda `k .default (mkConst ``Nat) (mkApp (mkConst ``Bag.q) (mkApp f (mkBVar 0)))

def points (id : String) (b : Band) (count : ℕ := 0) : CoreM Unit := do
  let start ← IO.monoMsNow
  let name := nameFor id
  let n := if count == 0 then b.r else count
  let c ← prepare b.s
  let d ← fromBand id n
  let ty := mkConst ``Bag
  for k in [0:n] do
    let (_,u) ← rowArgs d b k
    declarePoint name k (pairCandidate c u 0 b.s)
    if k%100 == 0 || k+1 == n then
      IO.println s!"{name}: {k+1}/{n} proposals in {(← IO.monoMsNow)-start}ms."
      (← IO.getStdout).flush
  let v := name ++ `bags
  declare v (Index.Build.natTo ty) (branch ty (mkConst ∘ bagAt name) 0 n)
  declare (name ++ `prices) (mkConst ``Words) (priceExpr (mkConst v))

end TrackPower.Window.Gen
