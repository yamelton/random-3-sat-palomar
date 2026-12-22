module
public import TrackReference.Diagonal
import all TrackReference.Diagonal
@[expose] public section


namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem diagTail (e : ℕ) (Q : Rule) (x y : ℕ)
    (hx : diagRow e Q = x) (hy : pairNat e Q.tail Q.tail = y) :
    pairNat e Q Q = x+y := by rw [← hx,← hy,diag_cons]

theorem diagNil (e : ℕ) : pairNat e [] [] = 0 := rfl

theorem restore (e : ℕ) (Q R : Rule) (x : ℕ) (h : Q = R)
    (k : pairNat e R R = x) : pairNat e Q Q = x := by rw [h]; exact k

def pos (n : Nat) := mkApp (mkConst `Int.ofNat) (mkRawNatLit n)

def setRows (name : Name) (pts : Array (Nat × Nat)) : CoreM Unit := do
  let mut q := mkApp (mkConst `List.nil [.zero]) (mkConst `ThreeSat.Quadrature.Point)
  for j in [0:pts.size] do
    let i := pts.size-(j+1)
    let pair := pts[i]!
    let p := mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Int) (mkConst `Int)
      (pos pair.1) (pos pair.2)
    let v := mkApp3 (mkConst `List.cons [.zero]) (mkConst `ThreeSat.Quadrature.Point) p q
    let key := Name.num name i
    addDecl (.defnDecl {name:=key,levelParams:=[],type:=mkConst `ThreeSat.Quadrature.Rule,value:=v,hints:=.regular 1,safety:=.safe})
    q := mkConst key

def rowsSame (name expected family : Name) : CoreM Unit := do
  let Q := mkConst expected
  let R := mkConst (Name.num family 0)
  let rule := mkConst `ThreeSat.Quadrature.Rule
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  addDecl (.thmDecl {name:=name, levelParams:=[],type:=mkApp3 (mkConst `Eq [.succ .zero]) rule Q R,value:=mkApp2 (mkConst `Eq.refl [.succ .zero]) rule Q})
  IO.println s!"{name} in {(← IO.monoMsNow)-t} ms {(← IO.getNumHeartbeats)-h} hb"
  (← IO.getStdout).flush

def verifyRows (name : Name) (ex : Nat) (q family same : Name)
    (rows : Array Nat) (pilot := false) : CoreM Unit := do
  let e := mkRawNatLit ex
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let mut s := 0
  let mut witness := mkApp (mkConst `TrackReference.diagNil) e
  for j in [0:rows.size] do
    let i := rows.size-(j+1)
    let Q := mkConst (Name.num family i)
    let x := rows[i]!
    let result := mkRawNatLit x
    let key := Name.num name i
    let expr := mkApp2 (mkConst `TrackReference.diagRow) e Q
    addDecl (.thmDecl {name:=key, levelParams:=[], type:=natEq expr result, value:=natRefl result})
    witness := mkApp6 (mkConst `TrackReference.diagTail)
      e Q result (mkRawNatLit s) (mkConst key) witness
    s := x+s
    if i%100 == 0 || pilot then
      IO.println s!"{name} through {i} of {rows.size} in {(← IO.monoMsNow)-t} ms {(← IO.getNumHeartbeats)-h} hb"
      (← IO.getStdout).flush
  unless pilot do
    let app := mkApp3 (mkConst `TrackReference.pairNat) e (mkConst q) (mkConst q)
    let proof := mkApp6 (mkConst `TrackReference.restore) e (mkConst q)
      (mkConst (Name.num family 0)) (mkRawNatLit s) (mkConst same) witness
    addDecl (.thmDecl {name:=name, levelParams:=[], type:=natEq app (mkRawNatLit s), value:=proof})

end TrackReference
