module
public import TrackBatch.CertificateWord
public import TrackMidpoint.LowRows
import all TrackMidpoint.LowRows
public import TrackMidpoint.Program
import all TrackMidpoint.Program
@[expose] public section


/-! Indexed front rows. A small identifier below each literal keeps
the kernel's expression cache from clashing on repeated low digits.
The shift discarding that identifier is checked in each equality. -/
namespace TrackMidpoint.Build
open Lean TrackBatch
set_option Elab.async false
set_option maxHeartbeats 0

def wideName := `TrackMidpoint.wideFront
def wideTy := mkConst ``LowRows.Row

def tagged (id x : Nat) : Expr :=
  mkApp2 (mkConst ``Nat.shiftRight) (TrackBatch.CertificateWord.encode ((x <<< 16) + id % 65536)) (mkRawNatLit 16)

/-- Compress the 1024-bit spacing used in outer products. The final
digit holds the sentinel, and the low sixteen bits hold the row tag. -/
def taggedWide (id x : Nat) : Expr :=
  let v := (x <<< 16) + id % 65536
  mkApp2 (mkConst ``Nat.shiftRight)
    (TrackBatch.CertificateWord.lanes 1024 167 0 v [16,8]) (mkRawNatLit 16)

def untag (e : Expr) : CoreM Nat := do
  unless e.isAppOfArity ``Nat.shiftRight 2 do throwError "expected shifted row word"
  return (← literal e.appFn!.appArg!) >>> (← literal e.appArg!)

def widen (x : Nat) : Nat := Id.run do
  let mut z := LowRows.sentinel
  for i in [:166] do
    z := z + (TrackPower.Dense.digit 128 x i <<< (1024*i))
  return z

def loadWide (k : Nat) : CoreM LowRows.Row := do
  let v ← Index.Build.readDefinition (Name.num wideName k)
  let #[a,b,c,d] := v.getAppArgs | throwError "expected four-field wide row"
  return ⟨← untag a, ← untag b, ← untag c, ← untag d⟩

def makeWide (count : Nat := 2600) : CoreM Unit := do
  let t ← IO.monoMsNow
  let spec := mkApp (mkConst ``LowRows.Present) (mkConst (packGroups false))
  let option := mkApp (mkConst ``Option [.zero]) wideTy
  let mut xs := #[]
  for b in [:(count+99)/100] do
    let beams ← loadRows false b
    for i in [:100] do
      let k := b*100+i
      if k >= count then break
      let some q := beams[i]? | throwError "missing front beam {k}"
      let x := q.re.word
      let y := q.im.word
      let v := mkApp4 (mkConst ``LowRows.Row.mk) (tagged (4*k) x) (tagged (4*k+1) y)
        (taggedWide (4*k+2) (widen x)) (taggedWide (4*k+3) (widen y))
      let target := Name.num wideName k
      let rhs := mkApp2 (mkConst ``Option.some [.zero]) wideTy (mkConst target)
      let h ← Index.Build.certified target wideTy (mkApp spec (mkRawNatLit k)) v (refl option rhs)
      xs := xs.push h
    IO.println s!"{wideName} verified {xs.size} rows in {(← IO.monoMsNow)-t}ms"
    (← IO.getStdout).flush
  let _ ← Index.Build.table wideName wideTy spec xs

end TrackMidpoint.Build
