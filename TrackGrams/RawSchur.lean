module
public import TrackGrams.Build
import all TrackGrams.Build
public import TrackGrams.RawWeights
import all TrackGrams.RawWeights
@[expose] public section


namespace TrackGrams
open SPA SPA.Global
open OrbitPanel (R Z)

abbrev Steps := List RawGram

def levelAt (g : Steps) (m : ℕ) := g[m]?.getD ⟨0,0⟩

def rawSquare (a : RawGram) (d i j : ℕ) : R :=
  let t := Nat.add (Nat.mul d i) j
  ⟨⟨digit a.lower t,bias640⟩,⟨digit a.upper t,bias640⟩⟩

def firstSquare (u : ℕ → RawEntry) (p d : ℕ) (g : Steps) :=
  let a := levelAt g 0
  testAll d (fun i => testAll d (fun j =>
    let t := triangle (max i j) (min i j)
    let v := u (Nat.add (Nat.mul p 153) t)
    let x := rawSquare a d i j
    Nat.beq x.l.p v.low && Nat.beq x.h.p v.high))

def schurOK (floor : R) (n : ℕ) (a b : RawGram) :=
  let x := rawSquare a (n+1)
  let y := rawSquare b n
  let p := x 0 0
  let inv := p.reciprocal
  floor.below p &&
    testAll n (fun i =>
      let w := (x (Nat.add i 1) 0).mul inv
      testAll n (fun j =>
        (y i j).same ((x (Nat.add i 1) (Nat.add j 1)).sub (w.mul (x (Nat.add j 1) 0)))))

def trialPivot (k : ℕ) (f : ℕ → Frame) (u : ℕ → RawEntry) (p : ℕ) (g : Steps) :=
  let d := (f p).dim
  firstSquare u p d g &&
    testAll d (fun m => schurOK (R.ofI (floorAt k)) (Nat.sub d (Nat.add m 1))
      (levelAt g m) (levelAt g (Nat.add m 1)))

namespace Build
open Lean

def packSquare {n : ℕ} (a : SquareBox n) : RawGram :=
  let m := a.toArray.flatMap (·.toArray)
  ⟨packBias m (·.lo),packBias m (·.hi)⟩

def steps : (n : ℕ) → SquareBox n → Steps
  | 0,_ => []
  | n+1,a => packSquare a :: steps n (schurBox a (recipPos (SPA.Global.entry a 0 0)))

def stepsExpr (g : Steps) :=
  let A := mkConst `TrackGrams.RawGram
  g.foldr (fun r t =>
    let v := mkApp2 (mkConst `TrackGrams.RawGram.mk) (mkRawNatLit r.lower) (mkRawNatLit r.upper)
    mkApp3 (mkConst `List.cons [.zero]) A v t) (mkApp (mkConst `List.nil [.zero]) A)

def Config.schurPlan (f : Config) : Table.Plan :=
  ⟨f.pivot,mkConst `TrackGrams.Steps,mkApp3 (mkConst `TrackGrams.trialPivot)
    (mkRawNatLit f.k) (table f.frames) (table f.entries)⟩

def Config.schurMake (f : Config) (p : ℕ) : CoreM Expr := do
  let r ← Readback.frame f.frames p
  let mut m := #[]
  for j in [:triangle r.dim 0] do
    let i := p*153+j
    let #[l,h] ← Readback.numbers (f.matrixPlan.valueKey i) | throwError s!"Invalid entry {i}"
    m := m.push (biasedPair l h)
  let g := steps r.dim (fromTriangle r.dim m)
  return stepsExpr g

def Config.schurAll (f : Config) :=
  f.schurPlan.all f.schurMake f.count

end Build
end TrackGrams
