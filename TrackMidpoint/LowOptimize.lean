module
public import TrackMidpoint.LowEmit
import all TrackMidpoint.LowEmit
public import TrackMidpoint.LowProgram
import all TrackMidpoint.LowProgram
@[expose] public section


/-! Proposals for programs with pre-resolved table indices. Definitions
and their equivalences are submitted to the kernel independently. -/
namespace TrackMidpoint.Low.Optimize
open Lean TrackBatch TrackPower.Dense Emit
set_option Elab.async false
set_option maxHeartbeats 0

def sourceType (wide : Bool) :=
  mkConst (if wide then ``Program.Expanded else ``Program.Compact)
def sourceBody (wide : Bool) :=
  mkConst (if wide then ``Program.expanded else ``Program.compact)
def sourceCheck (wide : Bool) :=
  mkConst (if wide then ``Program.expanded_valid else ``Program.compact_valid)
def programId (group : Name) (wide : Bool) (slot : Nat) :=
  Name.num (group ++ (if wide then `expanded else `compact)) slot

def unrollRange (s : Session) (v : Array (Nat × Nat)) (slot : Nat) (wide : Bool)
    (start stop : Nat) : Expr :=
  Id.run do
    let mut body := mkRawNatLit 0
    let pos := 20*(slot/5)+2*(slot%5)
    for k in [start:stop] do
      let x := mkConst (Name.num Build.wideName k)
      let item := if wide then
          let y := v[k]!
          mkApp3 (mkBVar 0) x (Build.tagged (2*k) y.1) (Build.tagged (2*k+1) y.2)
        else
          let c := s.T[k]!
          let atIndex := fun i => mkRawNatLit (digit 64 c (pos+i))
          mkApp5 (mkBVar 0) x (atIndex 0) (atIndex 1) (atIndex 10) (atIndex 11)
      body := mkApp2 (mkBVar 1) body item
    let ty := mkConst (if wide then ``Program.Weighted else ``Program.Source)
    return mkLambda `add .default (mkConst ``Program.Add) (mkLambda `f .default ty body)

def unroll (s : Session) (v : Array (Nat × Nat)) (slot : Nat) (wide : Bool) : Expr :=
  unrollRange s v slot wide 0 s.A.size

def prepare (s : Session) (v : Array (Nat × Nat)) (slot : Nat) (wide : Bool) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let #[r,M,T,_] := s.pred.getAppArgs | throwError "expected a slice predicate"
  let target := programId s.name wide slot
  let ty := sourceType wide
  Build.declare target ty (unroll s v slot wide)
  let want := mkApp5 (sourceBody wide) r M T (mkRawNatLit (slot/5)) (mkRawNatLit (slot%5))
  let tc ← IO.monoMsNow
  Build.prove (target ++ `ok) (Build.eq ty (mkConst target) want)
    (Build.refl ty (mkConst target))
  IO.println s!"{target}: checked program in {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
  (← IO.getStdout).flush

def tileProof (s : Session) (v : Array (Nat × Nat)) (p : Nat) (wide : Bool) (log : Bool := false) :
    CoreM Index.Build.Value := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let #[r,M,T,sx] := s.pred.getAppArgs | throwError "expected a slice predicate"
  let z := proposal s.A v s.sx (p%21)
  let name := Name.num (s.name ++ `tiles) p
  let target := programId s.name wide (p/21)
  let h := mkApp9 (sourceCheck wide) r M T sx (mkRawNatLit p) (mkConst name)
    (mkConst target) (mkConst (target ++ `ok)) (Build.refl (mkConst ``Nat) (mkConst name))
  let tc ← IO.monoMsNow
  let a ← Index.Build.certified name (mkConst ``Nat) (mkApp s.pred (mkRawNatLit p)) (Build.tagged p z) h
  if log then
    IO.println s!"{name}: {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
    (← IO.getStdout).flush
  return a

def generateTiles (name : Name) (r : Nat) (t : Expr) (T : Array Nat) (wide : Bool) : CoreM Unit := do
  let t₀ ← IO.monoMsNow
  let s ← setup name (← front r) T t
  let mut xs := #[]
  for slot in [:25] do
    let v := part s.A s.T (slot/5) (slot%5)
    prepare s v slot wide
    for d in [:21] do
      let p := slot*21+d
      xs := xs.push (← tileProof s v p wide (p ≤ 1 || d == 20))
    IO.println s!"{name} checked {xs.size}/525 tiles in {(← IO.monoMsNow)-t₀}ms"
    (← IO.getStdout).flush
  let _ ← Index.Build.table (name ++ `tiles) (mkConst ``Nat) s.pred xs

def rowProgram (group : Name) (i : Nat) := Name.num (group ++ `lines) (i%5)

def line (name : Name) (U : Array Factor) (a : Nat) : Expr := Id.run do
  let mut body := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Bool)
    (mkRawNatLit 0) (mkConst ``Bool.true)
  for j in [:830] do
    let p := (a*5+j%5)*21+j/5/8
    let z := mkConst (Name.num (name ++ `tiles) p)
    let u := U[j]!
    let k := mkRawNatLit j
    let q := mkApp5 (mkBVar 0) k (mkRawNatLit u.d) (Build.tagged j u.m) z
      (mkRawNatLit (j/5%8))
    body := mkApp3 (mkBVar 1) k q body
  return mkLambda `step .default (mkConst ``Program.Step)
    (mkLambda `f .default (mkConst ``Program.Action) body)

def checkLine (name : Name) (U : Array Factor) (a : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ty := mkConst ``Program.Line
  let target := rowProgram name a
  Build.declare target ty (line name U a)
  let want := mkApp4 (mkConst ``Program.line) (mkConst (name ++ `factors))
    (mkConst (name ++ `tiles)) (mkRawNatLit a) (mkRawNatLit 830)
  Build.prove (target ++ `ok) (Build.eq ty (mkConst target) want)
    (Build.refl ty (mkConst target))
  IO.println s!"{target}: verified in {(← IO.monoMsNow)-t}ms"

def generateRows (name : Name) (gap theta : Nat) (U : Array Factor)
    (W : Array Nat) (count : Nat := 830) : CoreM (Array Nat) := do
  let t₀ ← IO.monoMsNow
  let us := mkConst (name ++ `factors)
  let ws := mkConst (name ++ `tiles)
  let j := mkApp (mkConst ``Low.get) ws
  let pred := mkApp4 (mkConst ``RowOK) (mkRawNatLit gap) (mkRawNatLit theta) us j
  let label := name ++ `rows
  let mut out := #[]
  let mut xs := #[]
  for i in [:count] do
    if i < 5 then checkLine name U i
    let t ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    let z := testRow gap theta U W i
    out := out.push z
    let target := Name.num label i
    let prog := rowProgram name i
    let h := mkApp9 (mkConst ``Program.line_valid) (mkRawNatLit gap) (mkRawNatLit theta)
      us ws (mkRawNatLit i) (mkConst target) (mkConst prog) (mkConst (prog ++ `ok))
      (Build.natBoolRefl (mkConst target))
    let tc ← IO.monoMsNow
    let x ← Index.Build.certified target (mkConst ``Nat) (mkApp pred (mkRawNatLit i))
      (Build.tagged i z) h
    xs := xs.push x
    if i < 3 || i % 64 == 63 || i+1 == count then
      IO.println s!"{target}: {tc-t}+{(← IO.monoMsNow)-tc}ms, elapsed {(← IO.monoMsNow)-t₀}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
      (← IO.getStdout).flush
  let _ ← Index.Build.table label (mkConst ``Nat) pred xs
  return out

end TrackMidpoint.Low.Optimize
