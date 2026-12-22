module
public import TrackStair.Proposals
import all TrackStair.Proposals
public import TrackStairGrid.Decoded
import all TrackStairGrid.Decoded
public import TrackSlope.FastMix
import all TrackSlope.FastMix
@[expose] public section


/-! The transpose uses the same prefix as the pointwise evaluation.
Both the number of terms in the bias and the column total depend on the row. -/
namespace TrackStair.Build
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackBatch
open TrackPower.Window TrackPower.Window.Gen TrackSlope TrackSlope.Raw
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

noncomputable def mixed (m : Widths) (u : ℕ → Bag) (r j : ℕ) (v : Duet) :=
  tapeOK (Tape.make (fun i => TrackStair.decoded m u i j false) 12 0 r) v.1 &&
  tapeOK (Tape.make (fun i => TrackStair.decoded m u i j true) 12 0 r) v.2

def Mixed (m : Widths) (u : ℕ → Bag) (r j : ℕ) (v : Duet) := mixed m u r j v = true

theorem mix_table (m : Widths) (u : ℕ → Bag) (r : ℕ) (t : ℕ → Duet)
    (h : Index.Segment (Mixed m u r) 0 91 t) : MixOK r (TrackStair.decoded m u) t := by
  intro j hj
  have he := Bool.and_eq_true_iff.mp (show mixed m u r j (t j) = true from Index.atIndex h j hj)
  exact ⟨tapeOK_eq he.1,tapeOK_eq he.2⟩


abbrev Program := ℕ → (ℕ → ℕ) → Tape

def line (m : Widths) (u : ℕ → Bag) (r : ℕ) (b : Bool) : Program :=
  fun j y => Tape.make (fun i => removeAt (m i) (u i) j b (y (m i))) 12 0 r

noncomputable def fast (f g : Program) (j : ℕ) (v : Duet) :=
  tapeOK (f j (fun s => (((rearColumns j).get false).take s).total)) v.1 &&
  tapeOK (g j (fun s => (((rearColumns j).get true).take s).total)) v.2

theorem certified (m : Widths) (u : ℕ → Bag) (r : ℕ) (f g : Program)
    (hf : f = line m u r false) (hg : g = line m u r true)
    (j : ℕ) (v : Duet) (h : fast f g j v = true) : Mixed m u r j v := by
  subst f g
  exact h

def mix (sizes : Array ℕ) (xs : Array Bag) (c : Cols.Pair) (j : ℕ) (b : Bool) : Tape :=
  let v := sizes.map fun s => ((c.get b).take s).total
  Tape.make (fun i => removeAt (sizes.getD (i/64) 0) (xs.getD i Bag.empty) j b
    (v.getD (i/64) 0)) 12 0 xs.size

def emit (root : Name) (m : Expr) (sizes : Array Nat) (r : ℕ) (b : Bool) : CoreM Name := do
  let nm := root ++ (if b then `mixImag else `mixReal)
  let j := input 1
  let w := if b then ``Bag.im else ``Bag.re
  let term (i : ℕ) :=
    let s := sizes.getD (i/64) 0
    let y := N.mk (mkApp (mkBVar 0) (mkRawNatLit s))
    let x := mkConst (bagAt root i)
    let digit := ((field x w).shr (128*j)).mask 128
    let p := digit + lit (s*2^97)
    let n := field x ``Bag.atot*lit (2^47)+y*lit (2^50)
    (S.mk p n).div (lit (2^47))
  let body := (TapeCode.make term 12 0 r).put
  let target := mkApp4 (mkConst ``line) m (mkConst (root ++ `bags))
    (mkRawNatLit r) (Index.Build.bool b)
  Raw.specialize nm [(`j,nt),(`y,Index.Build.natTo nt)] (mkConst ``Tape) body target
  return nm

def buildTranspose (id : String) (sizes : Array Nat) (r n : ℕ) : CoreM Unit := do
  let t ← IO.monoMsNow
  let root := TrackStair.Build.root id
  let name := root ++ `tapes
  let u := mkConst (root ++ `bags)
  let rn := mkRawNatLit r
  let sn := mkConst (widths id)
  let pred := mkApp3 (mkConst ``Mixed) sn u rn
  let ty := mkConst ``Duet
  let bags ← loadBags root r
  let f ← emit root sn sizes r false
  let g ← emit root sn sizes r true
  let base := #[sn,u,rn,mkConst f,mkConst g,mkConst (f ++ `correct),mkConst (g ++ `correct)]
  let mut xs := #[]
  for j in [0:n] do
    let tk ← IO.monoMsNow
    let c ← loadColumn true j
    let re := mix sizes bags c j false
    let im := mix sizes bags c j true
    if re.bad+im.bad != 0 then throwError "Mix guard failed at {root} column {j}"
    let v := duetExpr re.data im.data
    let key := Name.num name j
    let num := mkRawNatLit j
    let pr := mkAppN (mkConst ``TrackStair.Build.certified) (base ++ #[num,mkConst key,reflTrue])
    let tk' ← IO.monoMsNow
    let h ← IO.getNumHeartbeats
    let val ← Index.Build.certified key ty (mkApp pred num) v pr
    xs := xs.push val
    if j%10 == 0 || j+1 == n then
      IO.println s!"{name}: {j+1}/{n}, {(← IO.monoMsNow)-t} ms, last {tk'-tk}+{(← IO.monoMsNow)-tk'} ms, {(← IO.getNumHeartbeats)-h}hb."
      (← IO.getStdout).flush
  let v ← Index.Build.table name ty pred xs
  if n == 91 then
    let P := mkApp3 (mkConst ``MixOK) rn (mkApp2 (mkConst ``TrackStair.decoded) sn u) v.data
    prove (root ++ `mix_ok) P (mkApp5 (mkConst ``mix_table) sn u rn v.data v.proof)

def buildMix (id : String) (b : Band) (sizes : Array Nat) := buildTranspose id sizes b.r 91

#print axioms certified
end TrackStair.Build

