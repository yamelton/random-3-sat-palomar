module
public import TrackGrams.Moment
import all TrackGrams.Moment
public import TrackGrams.RawPolys
import all TrackGrams.RawPolys
@[expose] public section


namespace TrackGrams.Seed
open SPA SPA.Global SPA.ThreeBox

def len (n r : Nat) := if r=17 then 18 else if n=0 then r+1 else r+2

def data (n r : Nat) :=
  if r=17 then Moment.moments n 17 else featureAt n r

def test (i : Nat) (v : RawGram) := v.test (data (i/18) (i%18)) (len (i/18) (i%18))

open Lean

def plan : Table.Plan :=
  ⟨`TrackGrams.Seeds,mkConst `TrackGrams.RawGram,mkConst `TrackGrams.Seed.test⟩

def make (i : Nat) : CoreM Expr := do
  let m := if i%18=17 then evenMoments (i/18) 17 else featureAt (i/18) (i%18)
  let v := RawGram.mk (packBias m (·.lo)) (packBias m (·.hi))
  unless test i v do throwError s!"Gram seed {i} failed"
  return mkApp2 (mkConst `TrackGrams.RawGram.mk) (mkRawNatLit v.lower) (mkRawNatLit v.upper)

end TrackGrams.Seed
