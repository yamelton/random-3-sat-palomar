module
public import TrackPower.Spec
import all TrackPower.Spec
@[expose] public section


/-! Make independently named intervals. The only source for each beam
is the checked order in the original array. All splits are checked by
the kernel, including the last partial interval. -/
namespace TrackPower.Window
open Lean ThreeSat Radar TrackMidpoint TrackMidpoint.Build
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def Located (i : ℕ) (p : PackedBeam) :=
  i < frontData.size ∧ Agreement 166 (beam frontData i) p ∧ Limits p

namespace Gen

def front (i : ℕ) := Name.num `TrackPower.located i
def evaluator (j : ℕ) := Name.num `TrackPower.segment j
def proof (g : Name) := mkConst (g ++ `ok)
def fieldAligned (rear : Bool) (start : ℕ) (qs : Expr) :=
  mkApp4 (mkConst ``Aligned) (mkRawNatLit (count rear)) (mkConst (chartName rear))
    (mkRawNatLit start) qs

def takeAligned (rear : Bool) (start : ℕ) (xs ys h : Expr) (right : Bool) :=
  mkApp6 (mkConst (if right then ``Aligned.right else ``Aligned.left))
    (mkRawNatLit (count rear)) (mkRawNatLit start) (mkConst (chartName rear)) xs ys h

def segment (start : ℕ) (xs hx : Expr) (qs : Array PackedBeam) : CoreM Unit := do
  let name := evaluator start
  let len := mkRawNatLit qs.size
  let i := mkRawNatLit start
  script name start xs qs
  let result := mkApp3 (mkConst ``Program) i len (mkConst name)
  let cert := mkApp7 (mkConst ``certified) i len xs (mkConst name) hx
    (refl (mkConst ``Nat) len) (mkConst (name ++ `eq))
  prove (name ++ `ok) result cert

def rawSplit (xs : Expr) (n : ℕ) : CoreM (Expr × Expr) := do
  let mut ys := xs
  let mut prefixValues := #[]
  for _ in [:n] do
    unless ys.isAppOfArity ``List.cons 3 do throwError "Incomplete packed data"
    prefixValues := prefixValues.push ys.appFn!.appArg!
    ys := ys.appArg!
  return (prefixValues.foldr (lcons packedTy) (lnil packedTy),ys)

def rearBlock (i : ℕ) (xs hx : Expr) (width : Nat) : CoreM Unit := do
  let mut rest := xs
  let mut h := hx
  let qs ← packedRows xs 200
  unless width > 0 && 200%width == 0 do throwError "Invalid segment size"
  for j in [0:200/width] do
    let pos := 200*i+j*width
    let (a,b) ← rawSplit rest width
    segment pos a (takeAligned true pos a b h false) (qs.extract (j*width) (j*width+width))
    h := takeAligned true pos a b h true
    rest := b

def frontBlock (i : ℕ) (xs hx : Expr) : CoreM Unit := do
  let mut rest := xs
  let mut h := hx
  for j in [0:100] do
    let pos := 100*i+j
    let p := front pos
    let row := rest.appFn!.appArg!
    rest := rest.appArg!
    declare p packedTy row
    let args := #[mkRawNatLit 166,mkRawNatLit pos,mkConst ``frontData,rest,mkConst p,h]
    let result := mkApp2 (mkConst ``Located) (mkRawNatLit pos) (mkConst p)
    prove (p ++ `ok) result (mkAppN (mkConst ``Aligned.head) args)
    h := mkAppN (mkConst ``Aligned.tail) args

def blocks (rear : Bool) (n : Nat) (width : Nat := 20) : CoreM Unit := do
  let start ← IO.monoMsNow
  let stride := if rear then 200 else 100
  let .defnInfo d ← getConstInfo (packGroups rear) | throwError "Expected groups"
  let mut gr := d.value
  let mut h := mkConst (if rear then `TrackPower.alignedRear else `TrackPower.alignedFront)
  for i in [0:n] do
    let block := mkConst (compactBlock rear i)
    let .defnInfo xs ← getConstInfo (compactBlock rear i) | throwError "Expected group"
    gr := gr.appArg!
    let rest := mkApp2 (mkConst ``List.flatten [.zero]) packedTy gr
    let hl := takeAligned rear (i*stride) block rest h false
    let next := Name.num (packGroups rear ++ `suffix) (i+1)
    prove next (fieldAligned rear ((i+1)*stride) rest) (takeAligned rear (i*stride) block rest h true)
    if rear then rearBlock i xs.value hl width else frontBlock i xs.value hl
    h := mkConst next
    if i%4 == 0 || i+1 == n then
      IO.println s!"{packGroups rear}: {i+1}/{n} blocks checked in {(← IO.monoMsNow)-start}ms."
      (← IO.getStdout).flush

def spanName (start n : ℕ) := Name.num (.num `TrackPower.span start) n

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
  prove (name ++ `ok) t (mkApp7 (mkConst ``glued) i u v (mkConst a) (mkConst b) (proof a) (proof b))
  return name

end Gen
end TrackPower.Window

