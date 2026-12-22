module
public import TrackOrbitPanel.ScalarData
import all TrackOrbitPanel.ScalarData
public import TrackGrams.Slice
import all TrackGrams.Slice
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.ThreeBox
open OrbitPanel (R Z ratio iter scalars)

def meshDecay := OrbitPanel.Exponential.fast (scalars.angle.over mesh).neg

structure Decays where
  low : ℕ
  high : ℕ

def Decays.get (d : Decays) (j : ℕ) :=
  R.positive (digit d.low j) (digit d.high j)

def Decays.test (d : Decays) :=
  (d.get 0).same R.one &&
    testAll 768 (fun j => (d.get (Nat.add j 1)).same ((d.get j).mul meshDecay))

def weightBase (base : ℕ) (t u : R) : R :=
  let u2 := u.mul u
  if base=1 then (u.scale 4).divP (R.one.add u2)
  else ((t.mul u).scale (if base=0 then 4 else 2)).divP (R.one.sub u2)

def weightStep (base : ℕ) (left : R) (i : ℕ) (w : R) : R :=
  let b := base+2*i
  w.mul (((ratio (b*b) 4).add (left.mul left)).over ((b+1)*(b+2)))

def cellWeight (n j : ℕ) (u : R) :=
  let base := baseMode n
  let w := weightBase base (ratio (j+1) mesh) u
  iter ((n-base)/2) w (weightStep base (ratio j mesh))

def rawWeight (d : Decays) (n j : ℕ) := cellWeight n j (d.get (Nat.add j 1))

def weightTest (d : Decays) (i z : ℕ) :=
  testAll 64 (fun k =>
    let j := Nat.add (Nat.mul 64 (Nat.mod i 12)) k
    let x := rawWeight d (Nat.div i 12) j
    x.good && (Z.pos 0).lt x.l && x.l.same (Z.pos (digit z k)))

def getWeight (u : ℕ → ℕ) (n j : ℕ) :=
  digit (u (Nat.add (Nat.mul 12 n) (Nat.div j 64))) (Nat.mod j 64)

namespace WeightData
open Lean

def propose : Decays :=
  let entries := decayTable (expNeg (neg (overNat pi mesh))) 768
  ⟨entries.foldr (fun x z => x.lo.toNat+(z <<< 640)) 0,
   entries.foldr (fun x z => x.hi.toNat+(z <<< 640)) 0⟩

def certify : CoreM Unit := do
  let v := propose
  let x := mkApp2 (mkConst `TrackGrams.Decays.mk) (mkRawNatLit v.low) (mkRawNatLit v.high)
  let name := `TrackGrams.measuredDecay
  RowTable.defeq name (mkConst `TrackGrams.Decays) x
  let lhs := mkApp (mkConst `TrackGrams.Decays.test) (mkConst name)
  RowTable.prove `TrackGrams.measuredDecay_ok (Table.yes lhs) Table.reflTrue

def plan : Table.Plan :=
  ⟨`TrackGrams.CellWeights,mkConst `Nat,mkApp (mkConst `TrackGrams.weightTest)
    (mkConst `TrackGrams.measuredDecay)⟩

def make (i : ℕ) : CoreM Expr := do
  let #[l,h] ← Readback.numbers `TrackGrams.measuredDecay | throwError "Incomplete decay data"
  return mkRawNatLit (candidate 64 (fun k => (rawWeight ⟨l,h⟩ (i/12) (64*(i%12)+k)).l.nat))

end WeightData
end TrackGrams
