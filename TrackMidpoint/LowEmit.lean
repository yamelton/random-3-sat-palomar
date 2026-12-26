module
public import TrackBatch.CertificateWord
public import TrackMidpoint.LowAfter
import all TrackMidpoint.LowAfter
public import TrackMidpoint.WideBuild
import all TrackMidpoint.WideBuild
public import TrackMidpoint.OpBuild
import all TrackMidpoint.OpBuild
@[expose] public section


/-! Metaprogram for numerical proposals in the retained test. The Lean
kernel checks each tile against the exact arithmetic and checks each row
of the signed test before advancing to the Gram factorization. -/
namespace TrackMidpoint.Low.Emit
open Lean ThreeSat Packet Cascade TrackBatch TrackPower.Dense
set_option Elab.async false
set_option maxHeartbeats 0

def forms (words : Nat → Nat) (k i j : Nat) :=
  digit 64 (words k) (Nat.add (Nat.mul 10 i) j)

def front (r : Nat) : CoreM (Array LowRows.Row) := do
  let mut v := #[]
  for k in [:r] do v := v.push (← Build.loadWide k)
  return v

def part (A : Array LowRows.Row) (T : Array Nat) (j l : Nat) :
    Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for k in [:A.size] do
    let x := A[k]!
    let t := T[k]!
    let q := 64*(20*j+2*l)
    let c := digit 64 t (q/64)
    let d := digit 64 t (q/64+1)
    let e := digit 64 t (q/64+10)
    let f := digit 64 t (q/64+11)
    out := out.push (LowWord.apply c d x.re x.im,LowWord.apply e f x.re x.im)
  return out

def rawSum (A : Array LowRows.Row) (values : Array (Nat × Nat)) (d : Nat) : Nat :=
  Id.run do
    let mut z := 0
    for k in [:A.size] do
      let x := A[k]!
      let y := values[k]!
      z := z + (x.wideRe * digit 1024 y.1 d + x.wideIm * digit 1024 y.2 d)
    return z

def proposal (A : Array LowRows.Row) (values : Array (Nat × Nat)) (sx d : Nat) : Nat :=
  finish A.size sx (rawSum A values d)

structure Session where
  name : Name
  A : Array LowRows.Row
  T : Array Nat
  sx : Nat
  pred : Expr

def setup (name : Name) (A : Array LowRows.Row) (T : Array Nat) (t : Expr) : CoreM Session := do
  let t₀ ← IO.monoMsNow
  if T.size < A.size then throwError "expected at least {A.size} form rows"
  let sx := side A.size (fun k => A[k]!)
  let id := name ++ `side
  Build.declare id (mkConst ``Nat) (TrackBatch.CertificateWord.encode sx)
  let want := mkApp2 (mkConst ``Low.side) (mkRawNatLit A.size) (mkConst Build.wideName)
  Build.prove (id ++ `ok) (Build.eq (mkConst ``Nat) (mkConst id) want)
    (Build.refl (mkConst ``Nat) (mkConst id))
  let pred := mkApp4 (mkConst ``SliceOK) (mkRawNatLit A.size) (mkConst Build.wideName) t (mkConst id)
  IO.println s!"{name}: checked initial sum for {A.size} rows in {(← IO.monoMsNow)-t₀}ms"
  (← IO.getStdout).flush
  return ⟨name,A,T,sx,pred⟩

def certify (s : Session) (v : Array (Nat × Nat)) (p : Nat) (log : Bool := false) :
    CoreM Index.Build.Value := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let z := proposal s.A v s.sx (p%21)
  let name := Name.num (s.name ++ `tiles) p
  let tc ← IO.monoMsNow
  let a ← Index.Build.certified name (mkConst ``Nat) (mkApp s.pred (mkRawNatLit p))
    (Build.tagged p z) (Build.refl (mkConst ``Nat) (mkConst name))
  if log then
    IO.println s!"{name}: {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
    (← IO.getStdout).flush
  return a

def generateTiles (name : Name) (r : Nat) (t : Expr) (T : Array Nat) : CoreM Unit := do
  let t₀ ← IO.monoMsNow
  let s ← setup name (← front r) T t
  let mut xs := #[]
  for j in [:5] do
    for l in [:5] do
      let v := part s.A s.T j l
      for d in [:21] do
        let p := (5*j+l)*21+d
        xs := xs.push (← certify s v p (p ≤ 1 || d == 20))
      IO.println s!"{name} checked {xs.size}/525 tiles in {(← IO.monoMsNow)-t₀}ms"
      (← IO.getStdout).flush
  let _ ← Index.Build.table (name ++ `tiles) (mkConst ``Nat) s.pred xs

def loadTiles (name : Name) : CoreM (Array Nat) := do
  let mut out := #[]
  for p in [:525] do
    let e ← Index.Build.readDefinition (Name.num (name ++ `tiles) p)
    out := out.push (← Build.untag e)
  return out

def factor (values : Array Nat) (i : Nat) : Factor :=
  let d := values[i]!
  ⟨d,(fNum left right (i/5) (i%5) * d).toNat⟩

def certifyFactors (name : Name) (d : Expr) (values : Array Nat) :
    CoreM (Array Factor) := do
  let t₀ ← IO.monoMsNow
  if values.size != 830 then throwError "expected 830 factors"
  let pred := mkApp (mkConst ``FactorOK) d
  let ty := mkConst ``Factor
  let label := name ++ `factors
  let mut out := #[]
  let mut xs := #[]
  for i in [:830] do
    let u := factor values i
    out := out.push u
    let id := Name.num label i
    let q := mkRawNatLit i
    let val := mkApp2 (mkConst ``Factor.mk) (mkRawNatLit u.d) (mkRawNatLit u.m)
    let pr := mkApp5 (mkConst ``factor_ok) d q (mkConst id)
      (Build.refl (mkConst ``Nat) (mkRawNatLit u.d))
      (Build.refl (mkConst ``Int) (mkApp (mkConst ``Int.ofNat) (mkRawNatLit u.m)))
    xs := xs.push (← Index.Build.certified id ty (mkApp pred q) val pr)
  let _ ← Index.Build.table label ty pred xs
  IO.println s!"{name} checked {xs.size} factors in {(← IO.monoMsNow)-t₀}ms"
  (← IO.getStdout).flush
  return out

def testRow (gap theta : Nat) (U : Array Factor) (W : Array Nat) (i : Nat) : Nat :=
  Id.run do
    let mut z := 0
    for j in [:830] do
      let q := code gap theta (fun k => U[k]!) (Low.get fun k => W[k]!) i j
      z := z + (q <<< (64*j))
    return z

def generateRows (name : Name) (gap theta : Nat) (U : Array Factor)
    (W : Array Nat) (count : Nat := 830) : CoreM (Array Nat) := do
  let t₀ ← IO.monoMsNow
  let us := mkConst (name ++ `factors)
  let j := mkApp (mkConst ``Low.get) (mkConst (name ++ `tiles))
  let pred := mkApp4 (mkConst ``RowOK) (mkRawNatLit gap) (mkRawNatLit theta) us j
  let label := name ++ `rows
  let mut out := #[]
  let mut xs := #[]
  for i in [:count] do
    let t ← IO.monoMsNow
    let z := testRow gap theta U W i
    out := out.push z
    let target := Name.num label i
    let tc ← IO.monoMsNow
    let x ← Index.Build.certified target (mkConst ``Nat) (mkApp pred (mkRawNatLit i))
      (Build.tagged i z) (Build.natBoolRefl (mkConst target))
    xs := xs.push x
    if i < 3 || i % 64 == 63 || i+1 == count then
      IO.println s!"{target}: {tc-t}+{(← IO.monoMsNow)-tc}ms, elapsed {(← IO.monoMsNow)-t₀}ms"
      (← IO.getStdout).flush
  let _ ← Index.Build.table label (mkConst ``Nat) pred xs
  return out

def replay (name : Name) : CoreM Unit := do
  let label := name ++ `rows
  let mut out := #[]
  for i in [:830] do
    let v ← Index.Build.readDefinition (Name.num label i)
    out := out.push (← Build.untag v)
  let H := mkApp (mkConst ``TrackPower.Dense.lane) (mkConst label)
  Gram.Generation.generate (name ++ `test) H 830 (2^45) (2^32) out

end TrackMidpoint.Low.Emit
