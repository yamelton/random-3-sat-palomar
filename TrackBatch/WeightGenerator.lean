module
public import TrackBatch.WeightBands
import all TrackBatch.WeightBands
public import TrackBatch.Proposed
import all TrackBatch.Proposed
@[expose] public section


namespace TrackBatch.WeightRows.Generation
open Radix Index Lean Index.Build ThreeSat ThreeSat.Discount

def name := `TrackBatch.WeightRows.matrix
def groupName (i : Nat) := Name.num (name ++ `group) i
def rowName (i : Nat) := Name.num name i
def ty := mkConst ``Data
def spec := mkApp (mkConst ``RowSpec) (mkConst ``proposed)

def generate (lo hi : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let mut vs := #[]
  for i in [lo:hi] do
    let v := (move (coord i)).toNat
    let z := stripes proposed v i 8
    let data := mkApp2 (mkConst ``Data.mk) (nat z.word) (nat z.total)
    let e := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Int)
      (mkApp (mkConst ``Int.ofNat) (nat v))
    let pf := mkApp6 (mkConst ``band_ok) (mkConst ``proposed) (nat v) (nat i) data e trueRefl
    let r ← certified (rowName i) ty (mkApp spec (nat i)) data pf
    vs := vs.push r
    if i % 180 == 179 then
      IO.println s!"W[{lo}..{i+1}) checked in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let _ ← table (groupName lo) ty spec vs lo
  IO.println s!"W[{lo}..{hi}) verified in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def finish (step : Nat) : CoreM Unit := do
  if step == 0 then throwError "expected a positive chunk size"
  let mut out := reference (groupName 0)
  for k in [1:(G+step-1)/step] do
    let i := k*step
    let j := min step (G-i)
    let x := out
    let y := reference (groupName i)
    let d := mkApp4 (mkConst ``branch) ty (nat i) x.data y.data
    let h := mkAppN (mkConst ``link) #[ty,spec,nat 0,nat i,nat j,x.data,y.data,x.proof,y.proof]
    out := ⟨d,h⟩
  let _ ← certified name (natTo ty) (mkApp4 (mkConst ``Segment) ty spec (nat 0) (nat G))
    out.data out.proof
  pure ()

end TrackBatch.WeightRows.Generation
