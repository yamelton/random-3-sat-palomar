module
public import TrackSlope.ExpProgram
import all TrackSlope.ExpProgram
public import TrackSlope.Factors
import all TrackSlope.Factors
@[expose] public section


namespace TrackSlope.Raw
open Lean

def read (w : Nat) (nm : Name) (i : N) :=
  ((N.mk (mkConst nm)).shr (lit w*i)).mask w

def factor (nm : Name) (i : N) : V :=
  let z := read 448 nm i
  ⟨⟨z.shr 128,0⟩,z.mask 128⟩

def edge (i : N) :=
  let off := lit offset
  1+(1-(i-off+(off-i)))

def check (x y a b : Name) (i j : N) :=
  let p := (read 176 a i * read 176 b j).shr 204 + 1
  let e := edge (i*1024+j)
  let v := (factor x i).mul (factor y j)
  v.testUp p e

def productProgram (nm x y a b : Name) : CoreM Unit := do
  let target := mkApp4 (mkConst ``TrackSlope.checkProduct)
    (mkConst x) (mkConst y) (mkConst a) (mkConst b)
  specialize nm [(`j,nt),(`k,nt)] (mkConst ``Bool) (check x y a b (input 1) (input 0)) target

def expProgram (nm a b : Name) : CoreM Unit := do
  let k := input 0
  let i := k/1024
  let j := k%1024
  let h := (read 176 a i * read 176 b j).shr 204 + 1
  let e := edge (i*1024+j)
  let body := mkApp2 (mkConst ``TrackSlope.Up.mk) h.e e.e
  specialize nm [(`k,nt)] (mkConst ``TrackSlope.Up) body
    (mkApp2 (mkConst ``TrackSlope.stepExp) (mkConst a) (mkConst b))

end TrackSlope.Raw
