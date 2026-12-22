module
public import TrackSlope.PriceAction
import all TrackSlope.PriceAction
public import TrackMidpoint.RearReady
import all TrackMidpoint.RearReady
public import TrackMidpoint.RearPacked
import all TrackMidpoint.RearPacked
@[expose] public section


/-! A second family of rear-row evaluators uses the price cache.
Its names are independent of TrackPower.Programs so that bands checked
with either family can occur in the same proof. -/
namespace TrackSlope.Priced
open Lean ThreeSat Radar TrackMidpoint TrackMidpoint.Build TrackPower.Window
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

theorem alignedRear : Aligned 91 rearData 0 rearPacked :=
  aligned rear_rep (of_decide_eq_true passed070)

def evaluator (j : ℕ) := Name.num `TrackSlope.segment j

def segment (start : ℕ) (xs hx : Expr) (qs : Array PackedBeam) : CoreM Unit := do
  let name := evaluator start
  let len := mkRawNatLit qs.size
  let i := mkRawNatLit start
  script name start xs qs
  let result := mkApp3 (mkConst ``Program) i len (mkConst name)
  let cert := mkApp7 (mkConst ``certified) i len xs (mkConst name) hx
    (refl (mkConst ``Nat) len) (mkConst (name ++ `eq))
  prove (name ++ `ok) result cert

def rearBlock (i : ℕ) (xs hx : Expr) (width : Nat) : CoreM Unit := do
  let mut rest := xs
  let mut h := hx
  let qs ← packedRows xs 200
  unless width > 0 && 200%width == 0 do throwError "Invalid segment size"
  for j in [0:200/width] do
    let pos := 200*i+j*width
    let (a,b) ← Gen.rawSplit rest width
    segment pos a (Gen.takeAligned true pos a b h false) (qs.extract (j*width) (j*width+width))
    h := Gen.takeAligned true pos a b h true
    rest := b

def blocks (n : Nat) (width : Nat := 20) : CoreM Unit := do
  let start ← IO.monoMsNow
  let .defnInfo d ← getConstInfo (packGroups true) | throwError "Expected groups"
  let mut gr := d.value
  let mut h := mkConst ``alignedRear
  for i in [0:n] do
    let block := mkConst (compactBlock true i)
    let .defnInfo xs ← getConstInfo (compactBlock true i) | throwError "Expected group"
    gr := gr.appArg!
    let rest := mkApp2 (mkConst ``List.flatten [.zero]) packedTy gr
    let hl := Gen.takeAligned true (i*200) block rest h false
    let next := Name.num `TrackSlope.suffix (i+1)
    prove next (Gen.fieldAligned true ((i+1)*200) rest) (Gen.takeAligned true (i*200) block rest h true)
    rearBlock i xs.value hl width
    h := mkConst next
    if i%4 == 0 || i+1 == n then
      IO.println s!"TrackSlope.segment: {i+1}/{n} blocks checked in {(← IO.monoMsNow)-start}ms."
      (← IO.getStdout).flush

def spanName (start n : ℕ) := Name.num (.num `TrackSlope.span start) n

partial def plan (start n : ℕ) (width : ℕ := 20) : CoreM Name := do
  if width == 0 || n == 0 || n % width != 0 then throwError "Invalid interval width {n}"
  if n == width then return evaluator start
  let name := spanName start n
  if (← getEnv).contains name then return name
  let d := (n/width/2)*width
  let a ← plan start d width
  let b ← plan (start+d) (n-d) width
  let i := mkRawNatLit start
  let u := mkRawNatLit d
  let v := mkRawNatLit (n-d)
  declare name (mkConst ``Evaluator) (mkApp4 (mkConst ``glue) u v (mkConst a) (mkConst b))
  let t := mkApp3 (mkConst ``Program) i (mkRawNatLit n) (mkConst name)
  prove (name ++ `ok) t (mkApp7 (mkConst ``glued) i u v (mkConst a) (mkConst b)
    (Gen.proof a) (Gen.proof b))
  return name

#print axioms alignedRear
end TrackSlope.Priced
