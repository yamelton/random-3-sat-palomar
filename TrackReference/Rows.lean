module
public import TrackReference.Pair
import all TrackReference.Pair
@[expose] public section


/-! Block equations checked one at a time by the kernel. The input
values are proposals only. Each is used as the right side of an
equality, reduced against the original rows. The checked prefix
proof is extended only by a proven equation. -/
namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Lean

def singlesA := singles atoms
def pairsA := two atoms
def dualFine := complement fine

def natEq (x y : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) x y
def natRefl (x : Expr) := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) x

def verifyPair (name : Name) (ex : Nat) (q r : Name) (n m : Nat)
    (rows : Array Nat) (pilot := false) : CoreM Unit := do
  let e := mkRawNatLit ex
  let Q := mkConst q
  let R := mkConst r
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let mut i := 0
  let mut s := 0
  let mut witness := mkApp3 (mkConst `TrackReference.init) e Q R
  for x in rows do
    let j := min m (n-i)
    let ix := mkRawNatLit i
    let stepLen := mkRawNatLit j
    let result := mkRawNatLit x
    let key := Name.num name i
    let expr := mkApp5 (mkConst `TrackReference.block) e Q R ix stepLen
    addDecl (.thmDecl {name:=key, levelParams:=[], type:=natEq expr result, value:=natRefl result})
    witness := mkAppN (mkConst `TrackReference.step)
      #[e,Q,R,ix,stepLen,mkRawNatLit s,result,witness,mkConst key]
    i := i+j
    s := s+x
    if i == n || (i/m)%50 == 0 || pilot then
      IO.println s!"{name} through {i} of {n} in {(← IO.monoMsNow)-t} ms {(← IO.getNumHeartbeats)-h} hb"
      (← IO.getStdout).flush
  unless pilot do
    unless i == n do throwError "Incomplete pair totals {name}"
    let v := mkRawNatLit s
    let len := mkRawNatLit n
    let app := mkApp3 (mkConst `TrackReference.pairNat) e Q R
    let proof := mkApp7 (mkConst `TrackReference.complete) e Q R len v witness (natRefl len)
    addDecl (.thmDecl {name:=name, levelParams:=[], type:=natEq app v, value:=proof})

end TrackReference
