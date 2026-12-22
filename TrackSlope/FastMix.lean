module
public import TrackPower.MixGen
import all TrackPower.MixGen
@[expose] public section


/-! Specialize the two transpose tapes for one band before checking their
columns. The symbolic conversion is performed once at variable column
and column sum. Every checked value uses the original tape predicate. -/
namespace TrackSlope.FastMix
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackBatch
open TrackPower.Window TrackPower.Window.Gen TrackSlope.Raw
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

abbrev Program := ℕ → ℕ → Tape

def line (s : ℕ) (u : ℕ → Bag) (r : ℕ) (b : Bool) : Program :=
  fun j y => Tape.make (fun i => removeAt s (u i) j b y) 12 0 r

noncomputable def fast (s : ℕ) (f g : Program) (j : ℕ) (v : Duet) :=
  tapeOK (f j (((rearColumns j).get false).take s).total) v.1 &&
  tapeOK (g j (((rearColumns j).get true).take s).total) v.2

theorem certified (s : ℕ) (u : ℕ → Bag) (r : ℕ) (f g : Program)
    (hf : f = line s u r false) (hg : g = line s u r true)
    (j : ℕ) (v : Duet) (h : fast s f g j v = true) : Mixed s u r j v := by
  subst f g
  exact h

def emit (root : Name) (s r : ℕ) (b : Bool) : CoreM Name := do
  let nm := root ++ (if b then `mixImag else `mixReal)
  let j := input 1
  let y := input 0
  let w := if b then ``Bag.im else ``Bag.re
  let term (i : ℕ) :=
    let x := mkConst (bagAt root i)
    let digit := ((field x w).shr (128*j)).mask 128
    let p := digit + lit (s*2^97)
    let n := field x ``Bag.atot*lit (2^47)+y*lit (2^50)
    (S.mk p n).div (lit (2^47))
  let body := (TapeCode.make term 12 0 r).put
  let target := mkApp4 (mkConst ``line) (mkRawNatLit s) (mkConst (root ++ `bags))
    (mkRawNatLit r) (Index.Build.bool b)
  Raw.specialize nm [(`j,nt),(`y,nt)] (mkConst ``Tape) body target
  return nm

def build (id : String) (s r n : ℕ) : CoreM Unit := do
  let t ← IO.monoMsNow
  let root := nameFor id
  let name := root ++ `tapes
  let u := mkConst (root ++ `bags)
  let rn := mkRawNatLit r
  let sn := mkRawNatLit s
  let pred := mkApp3 (mkConst ``Mixed) sn u rn
  let ty := mkConst ``Duet
  let bags ← loadBags root r
  let f ← emit root s r false
  let g ← emit root s r true
  let base := #[sn,u,rn,mkConst f,mkConst g,mkConst (f ++ `correct),mkConst (g ++ `correct)]
  let mut xs := #[]
  for j in [0:n] do
    let tk ← IO.monoMsNow
    let c ← loadColumn true j
    let re := mixEntry bags c r s j false
    let im := mixEntry bags c r s j true
    if re.bad+im.bad != 0 then throwError "Mix guard failed at {root} column {j}"
    let v := duetExpr re.data im.data
    let key := Name.num name j
    let num := mkRawNatLit j
    let pr := mkAppN (mkConst ``TrackSlope.FastMix.certified) (base ++ #[num,mkConst key,reflTrue])
    let tk' ← IO.monoMsNow
    let h ← IO.getNumHeartbeats
    let val ← Index.Build.certified key ty (mkApp pred num) v pr
    xs := xs.push val
    if j%10 == 0 || j+1 == n then
      IO.println s!"{name}: {j+1}/{n}, {(← IO.monoMsNow)-t} ms, last {tk'-tk}+{(← IO.monoMsNow)-tk'} ms, {(← IO.getNumHeartbeats)-h}hb."
      (← IO.getStdout).flush
  let v ← Index.Build.table name ty pred xs
  if n == 91 then
    let P := mkApp3 (mkConst ``MixOK) rn (mkApp2 (mkConst ``decoded) sn u) v.data
    prove (root ++ `mix_ok) P (mkApp5 (mkConst ``mix_table) sn u rn v.data v.proof)

def buildMix (id : String) (b : Band) := build id b.s b.r 91

#print axioms certified
end TrackSlope.FastMix
