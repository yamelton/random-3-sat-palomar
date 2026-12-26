module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public import TrackBatch.FormsParts
import all TrackBatch.FormsParts
public import TrackBatch.FormsRound
import all TrackBatch.FormsRound
public import TrackMidpoint.RearPacked
import all TrackMidpoint.RearPacked
@[expose] public section


/-! Metaprogram for instantiating the packed-word certificates. Each
checked chunk uses precisely the corresponding original rear block. -/
namespace TrackBatch.Forms.Generation
open Lean Index.Build TrackPower

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def radName (tag : String) := Name.str `TrackHigh ("W" ++ tag) ++ `rad
def partName (tag : String) := candidates tag ++ `parts

def listTy (a : Expr) := mkApp (mkConst ``List [.zero]) a
def nil (a : Expr) := mkApp (mkConst ``List.nil [.zero]) a
def cons (a x xs : Expr) := mkApp3 (mkConst ``List.cons [.zero]) a x xs

def nTy := mkConst ``Nat
def cTy := mkConst ``Cell
def rowTy := listTy cTy
def partsTy := mkConst ``Parts

def refl (ty x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x

/-- Pack two strips of 40-bit entries from each sheet. The original 80-bit
slots leave room for the subsequent weighted sum. -/
def sheetExpr (x : Nat) := CertificateWord.lanes 80 1820 (1 <<< 42) x [2]

/-- Reflection negates the imaginary coordinates. Off-parity entries
therefore tend to sum to 2^43-1 after rounding. Complement their 43
bits and store a small correction. The proposal is used only when it
reproduces the second sheet exactly. -/
def reflectionMask : Nat :=
  let stripe := Nat.mul (Nat.sub (2^43) 1) (CertificateWord.ones 160 91)
  let pair := Nat.add (Nat.shiftLeft stripe 80) (Nat.shiftLeft stripe 14560)
  Nat.mul pair (CertificateWord.ones 29120 5)

def reflected (x correction : Nat) := Nat.add (Nat.xor x reflectionMask) correction

def reflectedExpr (u : Expr) (x y : Nat) : Expr := Id.run do
  let correction := y - (x ^^^ reflectionMask)
  if reflected x correction != y then return sheetExpr y
  let v := CertificateWord.lanes 80 1820 0 correction [16]
  if correction.log2 ≥ CertificateWord.chunkBits && !v.isAppOfArity ``CertificateWord.restore 5 then
    return sheetExpr y
  return mkApp2 (mkConst ``reflected) u v

def cells (start : Nat) (terms : Array Nat) := Id.run do
  let mut out := nil cTy
  let put := fun j x tail =>
    cons cTy (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nTy nTy (nat (start+j)) x) tail
  if terms.size % 2 == 1 then
    out := put (terms.size-1) (sheetExpr terms.back!) out
  for i in [:terms.size/2] do
    let j := 2*(terms.size/2-1-i)
    let u := sheetExpr terms[j]!
    let v := reflectedExpr u terms[j]! terms[j+1]!
    out := put j u (put (j+1) v out)
  return out

def block (tag : String) (rad : Expr) (bs : Expr) (i : Nat) (terms : Array Nat) : CoreM Value := do
  let name := Name.num (partName tag) i
  let s := nat (i*200)
  let n := nat terms.size
  let ys := mkConst name
  let f := mkApp4 (mkConst ``Scale.Segment) rad s n bs
  let pf := mkApp7 (mkConst ``Scale.checked) rad s n bs ys (refl nTy n) trueRefl
  certified name rowTy f (cells (i*200) terms) pf

def sheets (tag : String) (s : Nat) (rad : Nat → Nat) (radExpr := mkConst (radName tag)) : CoreM Unit := do
  let s ← priceWidth tag s
  let t ← IO.monoMsNow
  let rows ← rearRows s
  let v := radii rad
  let root := TrackMidpoint.Build.packGroups true
  let mut blocks ← readDefinition root
  let mut out := #[]
  for i in [0:(s+199)/200] do
    let lo := 200*i
    let hi := min s (lo+200)
    let terms := (rows.extract lo hi).map fun (e,m) => sheet v e m
    let bs := blocks.appFn!.appArg!
    let ys ← block tag radExpr bs i terms
    out := out.push (bs,ys,blocks.appArg!)
    blocks := blocks.appArg!
    if i == 0 || i%5 == 4 then
      IO.println s!"window {tag} {hi}/{s} sheets in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let mut ys := nil rowTy
  let mut proof := trueRefl
  for i in [:out.size] do
    let k := out.size-1-i
    let lo := k*200
    let n := min 200 (s-lo)
    let some (bs,xs,tail) := out[k]? | throwError "incomplete sheet data"
    proof := if i == 0 then
        mkApp7 (mkConst ``Scale.last) radExpr (nat lo) (nat n) bs xs.data tail xs.proof
      else mkAppN (mkConst ``Scale.step) #[radExpr,nat lo,nat n,nat (s-lo-n),bs,xs.data,tail,ys,
        xs.proof,refl nTy (nat n),proof]
    ys := cons rowTy xs.data ys
  let spec := mkApp4 (mkConst ``Scale.Groups) radExpr (nat 0) (nat s) (mkConst root)
  let _ ← certified (partName tag) partsTy spec ys proof
  IO.println s!"window {tag} {s} sheets checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def valueProof (f s xs prices i w : Expr) :=
  let pairTy := mkApp2 (mkConst ``Prod [.zero,.zero]) nTy (mkConst ``Bool)
  let pair := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nTy (mkConst ``Bool) w (bool true)
  mkAppN (mkConst ``certifyRow) #[f,s,xs,prices,i,w,trueRefl,refl pairTy pair]

def replay (tag : String) (r s f : Nat) (ps := mkConst (prices tag)) : CoreM Unit := do
  let t ← IO.monoMsNow
  let name := candidates tag
  let parts := mkConst (partName tag)
  let pr := mkApp4 (mkConst ``FormRow) (nat f) (nat s) parts ps
  let mut values := #[]
  for k in [:r] do
    let cell := payload name k
    let w := mkConst cell
    let pf := valueProof (nat f) (nat s) parts ps (nat k) w
    prove (cell ++ `ok) (mkApp2 pr (nat k) w) pf
    values := values.push (reference cell)
    if k == 0 || k%100 == 99 then
      IO.println s!"window {tag}: {k+1}/{r} forms in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let combined ← assemble nTy pr values 0 0 r
  let spec := mkApp5 (mkConst ``Index.Segment) nTy pr (nat 0) (nat r) (mkConst (name ++ `words))
  prove (name ++ `words ++ `ok) spec combined.proof
  IO.println s!"window {tag}: {r} forms checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end TrackBatch.Forms.Generation
