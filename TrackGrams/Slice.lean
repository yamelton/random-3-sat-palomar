module
public import TrackGrams.RawBatch
import all TrackGrams.RawBatch
@[expose] public section


namespace TrackGrams

structure Slice where
  gaps : Nat
  damps : Nat
  sn : Nat

def span (T : Nat) := Nat.add (Nat.mul 8 T) 1

def sourceIndex (T part : Nat) :=
  Nat.add (Nat.mul 769 (Nat.div part T)) (Nat.mul 64 (Nat.mod part T))

def cellCount (T part : Nat) :=
  cond (Nat.beq (Nat.div part T) 8) 0 64

def dampAt (r : Frame) (g i : Nat) :=
  rawDamp r (shiftGap r (digit g i) (digit g (Nat.add i 1)))

def checkSlice (nodes : Nat → RawNode) (r : Frame) (T part : Nat) (v : Slice) : Bool :=
  let n := cellCount T part
  let k := sourceIndex T part
  blockOK (Nat.add n 1) (fun i => rawGap r (nodes (Nat.add k i))) v.gaps &&
    blockOK n (dampAt r v.gaps) v.damps &&
    Nat.beq (rawDamp r (digit v.gaps 0)) v.sn

def sliceTest (T : Nat) (nodes : Nat → RawNode) (frames : Nat → Frame) (i : Nat) (v : Slice) : Bool :=
  checkSlice nodes (frames (Nat.div i (span T))) T (Nat.mod i (span T)) v

def zeroVal (T : Nat) (src : Nat → Slice) (p n : Nat) :=
  (src (Nat.add (Nat.mul p (span T)) (Nat.mul n T))).sn

def cellVal (T : Nat) (src : Nat → Slice) (p n j : Nat) :=
  let b := Nat.add (Nat.mul p (span T)) (Nat.mul n T)
  digit (src (Nat.add b (Nat.div j 64))).damps (Nat.mod j 64)

namespace Readback
open Lean

def expr (n : Name) : CoreM Expr := do
  let some (.defnInfo d) := (← getEnv).toKernelEnv.find? n | throwError s!"Missing data {n}"
  return d.value

def nat (x : Expr) : CoreM Nat := do
  let .lit (.natVal i) := x | throwError "Expected natural literal"
  return i

def numbers (n : Name) : CoreM (Array Nat) := do
  (← expr n).getAppArgs.mapM nat

def node (i : Nat) : CoreM RawNode := do
  let #[a,b] ← numbers (GramTable.plan.valueKey i) | throwError s!"Invalid Gram node {i}"
  return ⟨a,b⟩

def frame (tag : Name) (i : Nat) : CoreM Frame := do
  let #[a,b,c,d,e,f,g,h,u,v,x,y] ← numbers (Name.num (tag ++ `value) i)
    | throwError s!"Invalid frame {i}"
  return ⟨a,b,c,d,e,f,g,h,u,v,x,y⟩

def slice (tag : Name) (i : Nat) : CoreM Slice := do
  let #[a,b,c] ← numbers (Name.num (tag ++ `value) i) | throwError s!"Invalid block {i}"
  return ⟨a,b,c⟩

end Readback

namespace SliceTable
open Lean

structure Config where
  tag : Name
  frames : Name
  T : Nat

def Config.plan (p : Config) : Table.Plan :=
  ⟨p.tag,mkConst `TrackGrams.Slice,mkApp3 (mkConst `TrackGrams.sliceTest)
    (mkRawNatLit p.T) (mkConst `TrackGrams.GramData.table) (mkConst (p.frames ++ `table))⟩

def Config.make (p : Config) (i : Nat) : CoreM Expr := do
  let r ← Readback.frame p.frames (i/span p.T)
  let part := i%span p.T
  let n := cellCount p.T part
  let b := sourceIndex p.T part
  let mut gs := 0
  for j in [:n+1] do
    let x := rawGap r (← Readback.node (b+j))
    gs := gs + (x <<< (640*j))
  let ds := candidate n (dampAt r gs)
  let sn := rawDamp r (digit gs 0)
  return mkApp3 (mkConst `TrackGrams.Slice.mk) (mkRawNatLit gs) (mkRawNatLit ds) (mkRawNatLit sn)

def five : Config := ⟨`TrackGrams.FiveSlices,`TrackGrams.FiveFrames,8⟩
def three : Config := ⟨`TrackGrams.ThreeSlices,`TrackGrams.ThreeFrames,12⟩
def four : Config := ⟨`TrackGrams.FourSlices,`TrackGrams.FourFrames,8⟩

end SliceTable
end TrackGrams
