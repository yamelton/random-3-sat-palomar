module
public import TrackGrams.Table
import all TrackGrams.Table
public import GlobalAudit.GramData
import all GlobalAudit.GramData
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.ThreeBox

def gramDim (code : Nat) : Nat := if code=0 then 15 else if code=1 then 17 else 14

structure RawGram where
  lower : Nat
  upper : Nat

def biasedPair (l h : Nat) : I := ⟨(l:Int)-bias640,(h:Int)-bias640⟩

def RawGram.get (r : RawGram) (i : Nat) :=
  biasedPair (digit r.lower i) (digit r.upper i)

def RawGram.test (r : RawGram) (m : Box) (len : Nat) :=
  decide (m.size=len) &&
  (List.range len).all fun i =>
    let x := m[i]!
    let y := r.get i
    ok x && decide (x.lo=y.lo ∧ x.hi=y.hi)

def gramTestAt (i : Nat) (r : RawGram) :=
  let d := gramDim (i/8)
  r.test (modeGram (i%8) d) (triangle d 0)

def packBias (xs : Array I) (f : I → Int) : Nat :=
  xs.foldr (fun x z => (f x+bias640).toNat + (z <<< 640)) 0

def proposeGram (i : Nat) : RawGram :=
  let m := modeGram (i%8) (gramDim (i/8))
  ⟨packBias m (·.lo),packBias m (·.hi)⟩

namespace GramCells
open Lean

def plan : Table.Plan :=
  ⟨`TrackGrams.GramValues,mkConst `TrackGrams.RawGram,mkConst `TrackGrams.gramTestAt⟩

def make (i : Nat) : CoreM Expr := do
  let v := proposeGram i
  unless gramTestAt i v do throwError s!"Gram proposal {i} failed"
  return mkApp2 (mkConst `TrackGrams.RawGram.mk) (mkRawNatLit v.lower) (mkRawNatLit v.upper)

end GramCells
end TrackGrams
