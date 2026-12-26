module
public import TrackOrbitPanel.MapProd0
import all TrackOrbitPanel.MapProd0
public meta import TrackOrbitPanel.MapProd0
public import TrackOrbitPanel.ColumnProof
import all TrackOrbitPanel.ColumnProof
public meta import TrackOrbitPanel.ColumnProof
@[expose] public section

/-!
Test the same linear combination with the two encodings in separate
declarations. Check the original column predicate as well as readback.
-/
namespace PortTests.MapWords
open Lean OrbitPanel
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200

def test (name : Name) (cs : Array Column) (folded : Bool) : CoreM Unit := do
  let mut count := 0
  let mut total := 0
  let mut acc := mkRawNatLit 0
  let mut bits := 0
  let t ← IO.monoMsNow
  for i in [:cs.size] do
    let x := cs[i]!
    let e := x.term
    let y ← Column.read e
    unless y.packed == x.packed && y.shift == x.shift && y.span == x.span && y.err == x.err do
      throwError "inexact column {i}"
    let w := if folded then e.getAppArgs[0]! else TrackBatch.CertificateWord.encode x.packed
    if w.isAppOfArity ``TrackBatch.CertificateWord.restore 5 then
      count := count+1
      bits := bits+((← TrackBatch.CertificateWord.read w.appArg!).log2+1)
    else bits := bits+(x.packed.log2+1)
    let id := Name.num name i
    Rows.define id (mkConst ``Nat) w
    let mul := 123987465920124177+3*i
    total := total+x.packed*mul
    acc := mkApp2 (mkConst ``Nat.add) acc (mkApp2 (mkConst ``Nat.mul) (mkConst id) (mkRawNatLit mul))
  let tc ← IO.monoMsNow
  Rows.check (name ++ `test) (mkApp2 (mkConst ``Nat.beq) acc (TrackBatch.CertificateWord.encode total))
  IO.println s!"{name} packed {count}/{cs.size}, {bits} bits. Setup {tc-t} ms, sum {(← IO.monoMsNow)-tc} ms"
  if folded && count == 0 then throwError "missing compressed columns"

run_cmd Lean.Elab.Command.liftCoreM do
  let tag := ProjectionKind.last.tag
  let s := ProjectionKind.last.spec `OrbitPanel.lowData
  let cs ← (Array.range 130).mapM fun j => do
    Column.read (← Rows.readField (← getEnv) tag (2*j))
  test `PortTests.MapWords.first cs false
  test `PortTests.MapWords.last cs true
  for i in [0,1,64,129,259] do
    let x ← Column.read (← Rows.readField (← getEnv) tag i)
    Rows.check (Name.num `PortTests.MapWords.valid i) (mkApp2 s.test (mkRawNatLit i) x.term)

#print axioms first.test
#print axioms last.test
end PortTests.MapWords
