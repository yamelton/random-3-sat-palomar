module
public import TrackReference.Combine
import all TrackReference.Combine
public import ThreeSat.Reference.GapData
import all ThreeSat.Reference.GapData
@[expose] public section


/-! Proposed moment vectors are produced with ordinary integer
operations to keep the files small. Every proposal used as evidence
is checked by addDecl against the coded sum by kernel conversion. -/

namespace TrackReference.Proposals
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def column (D : Int) (n : Nat) (x w : Int) : Nat := Id.run do
  let mut y := w
  let mut p := 0
  for i in [0:n] do
    p := p + ((y + (Cell.J:Int)).toNat <<< (368*i))
    y := y*(4*x-3*D)/(3*D)
  return p + (y.natAbs <<< (368*n))

def vector (D : Int) (n k : Nat) (L : List (Int × Int)) : Array Nat := Id.run do
  let mut v := Array.replicate (k+1) 0
  for p in L do
    let mut x := p.1
    let mut j := 0
    for _ in [0:k] do
      if D < 2*x then break
      x := 2*x
      j := j+1
    let z := if j == k then p.2.natAbs else 1 + (column D n x p.2 <<< 368)
    v := v.modify j (·+z)
  return v

def add (x y : Array Nat) := Array.zipWith Nat.add x y

def listTy := mkApp (mkConst `List [.zero]) (mkConst `Nat)
def lit (x : Array Nat) : Expr :=
  x.foldr (fun a l => mkApp3 (mkConst `List.cons [.zero]) (mkConst `Nat) (mkRawNatLit a) l)
    (mkApp (mkConst `List.nil [.zero]) (mkConst `Nat))

def eq (ty lhs rhs : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) ty lhs rhs
def refl (ty x : Expr) := mkApp2 (mkConst `Eq.refl [.succ .zero]) ty x

def verify (key : Name) (expr : Expr) (value : Array Nat) : CoreM Expr := do
  let v := lit value
  addDecl (.thmDecl {name:=key,levelParams:=[],type:=eq listTy expr v,value:=refl listTy v})
  return mkConst key

def log (name : Name) (i n t h : Nat) : CoreM Unit := do
  IO.println s!"{name} through {i} of {n} in {(← IO.monoMsNow)-t} ms {(← IO.getNumHeartbeats)-h} hb"
  (← IO.getStdout).flush

def gapData (Q R : Rule) : Rule :=
  Q.flatMap fun p => R.map fun q =>
    (Residual.rounded den square p.1 q.1,p.2*q.2)

def gapVerify (name : Name) (batch : Nat) (start := 0) (stop := 498) : CoreM Unit := do
  let Q := mkConst `ThreeSat.Reference.coarse
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let mut i := start
  let mut s := Array.replicate 47 0
  let mut witness := mkApp (mkConst `TrackReference.Gap.init) Q
  for _ in [0:stop] do
    if i ≥ stop then break
    let j := min batch (stop-i)
    let ix := mkRawNatLit i
    let stepLen := mkRawNatLit j
    let key := Name.num name i
    let vectorData := vector square 42 46 (gapData ((coarse.drop i).take j) coarse)
    let expr := mkApp3 (mkConst `TrackReference.Gap.block) Q ix stepLen
    let row ← verify key expr vectorData
    witness := mkApp7 (mkConst `TrackReference.Gap.step)
      Q ix stepLen (lit s) (lit vectorData) witness row
    i := i+j
    s := add s vectorData
    if i == stop || (i/batch)%50 == 0 then log name i stop t h
  if start == 0 && stop == 498 then
    let d := mkConst `ThreeSat.Reference.square
    let l := mkApp3 (mkConst `ThreeSat.Residual.gaps) (mkConst `ThreeSat.Reference.den) d Q
    let expr := mkApp4 (mkConst `TrackReference.Cell.summary) d (mkRawNatLit 42) (mkRawNatLit 46) l
    let n := mkRawNatLit stop
    let v := lit s
    let proof := mkApp5 (mkConst `TrackReference.Gap.complete)
      Q n v witness (refl (mkConst `Nat) n)
    addDecl (.thmDecl {name:=name,levelParams:=[],type:=eq listTy expr v,value:=proof})

def oppositeVerify (name : Name) : CoreM Unit := do
  let d := mkConst `ThreeSat.Reference.square
  let l := mkApp (mkConst `ThreeSat.Quadrature.opposite) (mkConst `ThreeSat.Reference.gapRule)
  let expr := mkApp4 (mkConst `TrackReference.Cell.summary) d (mkRawNatLit 42) (mkRawNatLit 46) l
  let _ ← verify name expr (vector square 42 46 (opposite gapRule))

end TrackReference.Proposals
