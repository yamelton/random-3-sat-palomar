module
public import TrackBatch.CertificateWord
import all TrackBatch.CertificateWord
public meta import TrackBatch.CertificateWord
public import TrackMidpoint.LowDirect
import all TrackMidpoint.LowDirect
public import PortTests.Gram
import all PortTests.Gram
@[expose] public section

/-! Compare the compressed witnesses with an independent expression for
the whole numeral. Test odd lengths, both slice orientations, the last
short strip, the widened sentinel row, and a digit too large to pack. -/
namespace PortTests.LanePacking
open Lean TrackBatch.CertificateWord
set_option Elab.async false
set_option maxHeartbeats 0

def sample (w n b : Nat) :=
  ones w n * b + (7 <<< (w*(n-1))) + (13 <<< (w*(n/2))) + 29

def test (nm : Name) (w n b q : Nat) : CoreM Unit := do
  let z := sample w n b
  let v := lanes w n b z [q]
  unless v.isAppOfArity ``restore 5 && (← read v) == z do
    throwError "could not compress {nm}"
  let x := mkApp3 (mkConst ``sample) (mkRawNatLit w) (mkRawNatLit n) (mkRawNatLit b)
  let t := mkConst ``Nat
  let ty := mkApp3 (mkConst ``Eq [.succ .zero]) t x v
  let pr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) t x
  addDecl (.thmDecl {name:=nm,levelParams:=[],type:=ty,value:=pr})

run_cmd Lean.Elab.Command.liftCoreM do
  for (w,n,q,b) in [(96,2893,5,0),(96,830,3,0),(128,2893,4,2^48),
      (128,2893,6,0),(128,166,2,0),(128,11200,2,0),
      (1024,167,16,0),(1024,167,8,0)] do
    test (Name.str `PortTests.LanePacking s!"w{w}q{q}n{n}") w n b q
  let z := (1 <<< (128*2893))-1
  let plain := lanes 128 2893 (1<<<48) z [5,4,3,2]
  unless !plain.isAppOfArity ``restore 5 && (← read plain) == z do
    throwError "overflow fallback changed a word"

#print axioms TrackBatch.CertificateWord.tryPack_exact
#print axioms TrackMidpoint.Low.Direct.split_valid
#print axioms PortTests.Gram.test.valid
end PortTests.LanePacking
