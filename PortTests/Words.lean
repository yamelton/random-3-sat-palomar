module
public import TrackBatch.CertificateWord
import all TrackBatch.CertificateWord
public meta import TrackBatch.CertificateWord
public import TrackGrams.GramRaw
import all TrackGrams.GramRaw
public meta import TrackGrams.GramRaw
@[expose] public section

/-! Round trips at chunk boundaries and real Gram and orbit witnesses. -/
namespace PortTests.Words
open Lean TrackGrams TrackBatch.CertificateWord
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  for n in [0,1,8191,8192,8193,16384,16385,370225,1433520] do
    for v in [(1 <<< n)-1,1 <<< n,(1 <<< n)+17] do
      unless (← read (encode v)) == v do throwError "bad word at bit {n}"
  for i in [0,1,7,128,255,512,769,2692,5011,6152] do
    let x ← GramTable.make i
    let name := Name.str `PortTests.Words s!"gram{i}"
    let test := mkApp2 (mkConst `TrackGrams.acceptsRaw) (mkRawNatLit i) x
    RowTable.prove name (Table.yes test) Table.reflTrue
    unless (← read x.appFn!.appArg!) == (proposeNode i).re do
      throwError "bad Gram readback at {i}"
  for i in [0,1,127,512,513,1282,2153,6720,8493,9746] do
    let n := i / 513
    let j := i % 513
    let v := packedEval 1 n j 256
    let rhs := RowTable.rowTerm v
    let lhs := mkApp4 (mkConst `TrackGrams.packedEval) (mkRawNatLit 1)
      (mkRawNatLit n) (mkRawNatLit j) (mkRawNatLit 256)
    let eq := mkApp3 (mkConst `Eq [.succ .zero]) RowTable.rowTy lhs rhs
    let pr := mkApp2 (mkConst `Eq.refl [.succ .zero]) RowTable.rowTy rhs
    RowTable.prove (Name.str `PortTests.Words s!"orbit{i}") eq pr
    let y ← RowTable.readRow rhs
    unless y.rl == v.rl && y.rh == v.rh && y.il == v.il && y.ih == v.ih &&
        y.ls == v.ls && y.hs == v.hs do
      throwError "bad orbit readback at {i}"
    if i == 1 && !rhs.isAppOfArity ``RowTable.expand 5 then
      throwError "expected a single packed word"
    if i == 512 && !rhs.isAppOfArity ``RowTable.bounds 6 then
      throwError "expected a separate width"

#print axioms gram6152
#print axioms orbit9746
end PortTests.Words
