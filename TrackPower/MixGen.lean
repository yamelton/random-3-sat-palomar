module
public import TrackPower.MixProof
import all TrackPower.MixProof
@[expose] public section


namespace TrackPower.Window.Gen
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackBatch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def loadBags (nm : Name) (r : Nat) : CoreM (Array Bag) := do
  let mut out := #[]
  for k in [:r] do
    let v ← Index.Build.readDefinition (bagAt nm k)
    let #[q,t,h,p,n,a,b,e,x,y] := v.getAppArgs | throwError "expected Bag"
    out := out.push ⟨← readN q.constName!,← literal t,← literal h,← literal p,← literal n,
      ← literal a,← literal b,← literal e,← literal x,← literal y⟩
  return out

def mixEntry (xs : Array Bag) (c : Cols.Pair) (r s j : ℕ) (b : Bool) : Tape :=
  let v := ((c.get b).take s).total
  Tape.make (fun i => removeAt s (xs.getD (min i (xs.size-1)) Bag.empty) j b v) 12 0 r

def buildMix (id : String) (b : Band) (pilot := 0) (nr := 0) : CoreM Unit := do
  let t ← IO.monoMsNow
  let nm := nameFor id
  let name := nm ++ `tapes
  let u := mkConst (nm ++ `bags)
  let r := mkRawNatLit b.r
  let s := mkRawNatLit b.s
  let pred := mkApp3 (mkConst ``Mixed) s u r
  let ty := mkConst ``Duet
  let bags ← loadBags nm (if nr == 0 then b.r else nr)
  let mut xs := #[]
  let n := if pilot == 0 then 91 else pilot
  for j in [0:n] do
    let tk ← IO.monoMsNow
    let c ← loadColumn true j
    let re := mixEntry bags c b.r b.s j false
    let im := mixEntry bags c b.r b.s j true
    if re.bad+im.bad != 0 then throwError "Mix guard failed at {nm} column {j}"
    let v := duetExpr re.data im.data
    let tk' ← IO.monoMsNow
    let h ← IO.getNumHeartbeats
    let val ← Index.Build.certified (Name.num name j) ty (mkApp pred (mkRawNatLit j)) v reflTrue
    xs := xs.push val
    if j%10 == 0 || j+1 == n then
      IO.println s!"{name}: {j+1}/{n}, {(← IO.monoMsNow)-t} ms, last {tk'-tk}+{(← IO.monoMsNow)-tk'} ms, {(← IO.getNumHeartbeats)-h}hb."
      (← IO.getStdout).flush
  let v ← Index.Build.table name ty pred xs
  if n == 91 then
    let P := mkApp3 (mkConst ``MixOK) r (mkApp2 (mkConst ``decoded) s u) v.data
    prove (nm ++ `mix_ok) P (mkApp5 (mkConst ``mix_table) s u r v.data v.proof)

end TrackPower.Window.Gen

