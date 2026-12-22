module
public import TrackGrams.RawGram
import all TrackGrams.RawGram
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.ThreeBox

def featureAt (n r : Nat) :=
  ((rowInts n (r+1)).map (fun a => rat a (featureDen (r+1)))).toArray

def coeffAt (n r : Nat) :=
  (featureAt n r).mapIdx fun i v => overNat v (i+1)

structure RawPoly where
  len : Nat
  lower : Nat
  opposite : Nat

def decodePair (a b : Nat) : I :=
  ⟨(a:Int)-bias640,(bias640:Int)-b⟩

def RawPoly.get (p : RawPoly) (i : Nat) :=
  decodePair (digit p.lower i) (digit p.opposite i)

def RawPoly.test (p : RawPoly) (m : Box) :=
  decide (m.size=p.len) &&
    (List.range p.len).all fun i =>
      let a := m[p.len-(i+1)]!
      let b := p.get i
      ok a && decide (a.lo=b.lo ∧ a.hi=b.hi)

def polyTest (i : Nat) (p : RawPoly) :=
  p.test (coeffAt (i/17) (i%17))

def proposePoly (i : Nat) : RawPoly :=
  let m := (coeffAt (i/17) (i%17)).reverse
  ⟨m.size,packBias m (·.lo),packBias m (fun a => -a.hi)⟩

namespace PolyData
open Lean

def plan : Table.Plan :=
  ⟨`TrackGrams.Polynomials,mkConst `TrackGrams.RawPoly,mkConst `TrackGrams.polyTest⟩

def make (i : Nat) : CoreM Expr := do
  let v := proposePoly i
  unless polyTest i v do throwError s!"Feature proposal {i} failed"
  return mkApp3 (mkConst `TrackGrams.RawPoly.mk) (mkRawNatLit v.len)
    (mkRawNatLit v.lower) (mkRawNatLit v.opposite)

end PolyData
end TrackGrams
