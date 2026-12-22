module
public import TrackGrams.GramProof
import all TrackGrams.GramProof
public import TrackGrams.GramPrefix
import all TrackGrams.GramPrefix
@[expose] public section


/- The proposal generator reads back previously checked literals. These
   values are used to propose entry bounds, never as a proof of equality. -/
namespace TrackGrams
open SPA SPA.Global

def pivotInput (k : ℕ) (f : ℕ → Frame) (u : ℕ → RawEntry) (p _ : ℕ) :=
  pivotTest k f u p

namespace Build
open Lean

structure Config where
  k : Nat
  code : Nat
  T : Nat
  count : Nat
  frames : Name
  slices : Name
  packs : Name
  entries : Name
  pivot : Name

def three : Config :=
  ⟨3,0,12,4,`TrackGrams.ThreeFrames,`TrackGrams.ThreeSlices,`TrackGrams.ThreePacks,
    `TrackGrams.ThreeEntries,`TrackGrams.ThreePivot⟩
def four : Config :=
  ⟨4,1,8,16,`TrackGrams.FourFrames,`TrackGrams.FourSlices,`TrackGrams.FourPacks,
    `TrackGrams.FourEntries,`TrackGrams.FourPivot⟩
def five : Config :=
  ⟨5,2,8,2,`TrackGrams.FiveFrames,`TrackGrams.FiveSlices,`TrackGrams.FivePacks,
    `TrackGrams.FiveEntries,`TrackGrams.FivePivot⟩

def table (n : Name) := mkConst (n ++ `table)

def Config.packPlan (f : Config) : Table.Plan :=
  ⟨f.packs,mkConst `Nat,mkApp5 (mkConst `TrackGrams.packTest)
    (mkRawNatLit f.code) (mkRawNatLit f.T) (table f.frames) (table f.slices)
    (table `TrackGrams.CellWeights)⟩

def Config.makePack (f : Config) (i : Nat) : CoreM Expr := do
  let p := i/(8*f.T)
  let n := i/f.T%8
  let b := i%f.T
  let j := p*span f.T + n*f.T
  let sn := (← Readback.slice f.slices j).sn
  let t ← Readback.slice f.slices (j+b)
  let w ← Readback.nat (← Readback.expr (WeightData.plan.valueKey (12*n+b)))
  return mkRawNatLit (candidate 64 (packCell sn t.damps w))

def Config.packAll (f : Config) :=
  f.packPlan.all f.makePack (f.count*8*f.T)

def Config.runExpr (f : Config) :=
  mkApp5 (mkConst `TrackGrams.Run.mk) (mkRawNatLit f.code) (mkRawNatLit f.T)
    (table f.frames) (table f.slices) (table f.packs)

def Config.trialExpr (f : Config) :=
  mkApp2 (mkConst `TrackGrams.Run.trial) f.runExpr (mkConst `TrackGrams.catalog)

def Config.matrixPlan (f : Config) : Table.Plan :=
  ⟨f.entries,mkConst `TrackGrams.RawEntry,
    mkApp (mkConst `TrackGrams.matrixTest) f.trialExpr⟩

def Config.pivotPlan (f : Config) : Table.Plan :=
  ⟨f.pivot,mkConst `Nat,mkApp3 (mkConst `TrackGrams.pivotInput)
    (mkRawNatLit f.k) (table f.frames) (table f.entries)⟩

def Config.pivotAll (f : Config) :=
  f.pivotPlan.all (fun _ => pure (mkRawNatLit 0)) f.count

def readTable {α : Type} (n : Nat) (fallback : α) (get : Nat → CoreM α) :
    CoreM (Nat → α) := do
  let v ← (List.range n).toArray.mapM get
  return fun i => v[i]?.getD fallback

def readBook : CoreM Catalog := do
  let g ← readTable 8 (RawGram.mk 0 0) fun n => do
    let #[l,h] ← Readback.numbers (GramCells.plan.valueKey (8+n)) | throwError s!"Gram {n}"
    return ⟨l,h⟩
  let a ← readTable 1632 (Averages.mk 0 0 0 0 0) fun n => do
    let #[p,q,s,l,h] ← Readback.numbers (AverageData.plan.valueKey n) | throwError s!"Averages {n}"
    return ⟨p,q,s,l,h⟩
  return ⟨fun _ => ⟨0,0⟩,fun i => g (i%8),a,fun _ => 0⟩

def Config.readRun (f : Config) : CoreM Run := do
  let r ← readTable f.count (default : Frame) (Readback.frame f.frames)
  let s ← readTable (f.count*span f.T) (Slice.mk 0 0 0) (Readback.slice f.slices)
  let p ← readTable (f.count*8*f.T) 0 fun n => do
    Readback.nat (← Readback.expr (f.packPlan.valueKey n))
  return ⟨f.code,f.T,r,s,p⟩

def Config.readTrial (f : Config) : CoreM (Nat → Trial) := do
  return (← f.readRun).trial (← readBook)

def entry (t : Nat → Trial) (i : Nat) : CoreM Expr := do
  let e := t (i/153)
  let r := rowNumber (i%153) 16
  let c := i%153-triangle r 0
  let y := if r<e.frame.dim then (matrixAt e r c 8).score.value else zero
  let v := RawEntry.mk (y.lo+bias640).toNat (y.hi+bias640).toNat
  return mkApp2 (mkConst `TrackGrams.RawEntry.mk) (mkRawNatLit v.low) (mkRawNatLit v.high)

def Config.matrixGroup (f : Config) (a b : Nat) : CoreM Unit := do
  let t ← f.readTrial
  f.matrixPlan.group (entry t) a b

def Config.matrixAll (f : Config) : CoreM Unit := do
  let t ← f.readTrial
  f.matrixPlan.all (entry t) (153*f.count)

end Build
end TrackGrams
