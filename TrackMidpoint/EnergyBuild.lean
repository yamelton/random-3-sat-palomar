module
public import TrackMidpoint.EnergyCertificate
import all TrackMidpoint.EnergyCertificate
public import TrackMidpoint.FastBuild
import all TrackMidpoint.FastBuild
@[expose] public section

/-!
Untrusted proposals for the retained cost programs and the columns
of the quadratic form. Each original block is linked to its own
specializations before the columns are checked in small groups.
-/
namespace TrackMidpoint.Energy.Generate
open Lean TrackBatch TrackMidpoint.Build
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def root (rear : Bool) :=
  if rear then `TrackMidpoint.rearBound else `TrackMidpoint.frontBound

def cut (rear : Bool) := if rear then 7 else 5

def nTy := mkConst ``Nat
def progTy := mkConst ``Program
def nat := mkRawNatLit
def bool := WeightTable.bool

/-- Several thousand rear rows have the same low digit. Keep an
eight-bit row tag until the last shift to separate these expressions in
the kernel cache. The definition of the program checks its removal. -/
def compile (rear : Bool) (block m : Nat) (ws : Array Nat) : Expr := Id.run do
  let mut out := nat 0
  for w in ws.reverse, j in [:ws.size] do
    let x := if rear then
        let z := (w <<< 8) + (200*block+j)%256
        mkApp2 (mkConst ``Nat.shiftRight) (CertificateWord.lanes 320 m 0 z [5]) (nat 8)
      else CertificateWord.lanes 320 m 0 w [5]
    out := mkApp2 (mkBVar 1) (mkApp (mkBVar 0) x) out
  let fn := Index.Build.natTo nTy
  return mkLambda `add .default (Index.Build.natTo fn)
    (mkLambda `term .default fn out)

structure State where
  blocks : Expr
  size : Nat
  near : Expr
  matrix : Expr
  proof : Expr
  words : Array Nat

def beginAt (rear : Bool) (k : Nat) : State :=
  ⟨lnil packedRowsTy,0,mkConst ``Fast.zero,mkConst ``empty,
    mkApp3 (mkConst ``start) (nat (count rear)) (nat k) (bool rear),#[]⟩

def addBlock (name : Name) (rear : Bool) (k i : Nat) (s : State) : CoreM State := do
  let n := count rear
  let b := bool rear
  let cutExpr := nat k
  let xs := mkConst (compactBlock rear i)
  let input ← loadRows rear i
  let qs := used rear input.toList
  let keptRows := (keep k qs).toArray
  let ws := (packed (n+3) (rows n k qs)).toArray
  let c := Name.num (name ++ `terms) i
  let p := Name.num (name ++ `packed) i
  declare c codeTy (indexedCode false i keptRows)
  declare p progTy (compile rear i (n+3) ws)
  let lhs := mkApp3 (mkConst ``kept) b cutExpr xs
  let rhs := mkApp4 (mkConst ``build) b (nat n) cutExpr xs
  prove (c ++ `ok) (eq codeTy lhs (mkConst c)) (refl codeTy (mkConst c))
  prove (p ++ `ok) (eq progTy rhs (mkConst p)) (refl progTy (mkConst p))
  let near := mkApp2 (mkConst ``Fast.join)
    (mkApp3 (mkConst ``Fast.execute) (bool false) (nat n) (mkConst c)) s.near
  let matrix := mkApp2 (mkConst ``merge) (mkApp (mkConst ``unpack) (mkConst p)) s.matrix
  let size := ws.size+s.size
  let blocks := lcons packedRowsTy xs s.blocks
  let h := mkAppN (mkConst ``step) #[nat n,cutExpr,b,xs,s.blocks,nat ws.size,nat s.size,
    mkConst c,mkConst p,s.near,s.matrix,reflTrue,reflTrue,refl nTy (nat 0),
    reflTrue,refl nTy (nat ws.size),mkConst (c ++ `ok),mkConst (p ++ `ok),s.proof]
  let claim := mkApp7 (mkConst ``Stored) (nat n) cutExpr b blocks (nat size) near matrix
  let label := Name.num (name ++ `stored) i
  prove label claim h
  return ⟨blocks,size,near,matrix,mkConst label,s.words ++ ws⟩

def prepare (name : Name) (rear : Bool) (k start len : Nat) : CoreM State := do
  let t ← IO.monoMsNow
  let mut s := beginAt rear k
  for j in [:len] do
    s ← addBlock name rear k (start+len-1-j) s
    if j%10 == 0 || j+1 == len then
      IO.println s!"{name} {j+1}/{len} blocks, {s.size} coordinates, {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  return s

def compute (ws : Array Nat) (i : Nat) : Nat := Id.run do
  let shift := 320*i
  let mut z := 0
  for w in ws do
    z := z + ((w >>> shift) &&& (2^57-1))*w
  return z

def table (name : Name) (m : Nat) (s : State) : CoreM Index.Build.Value := do
  let t ← IO.monoMsNow
  let mut vals := #[]
  for i in [:m] do
    let z := compute s.words i
    let id := Name.num (name ++ `column) i
    declare id nTy (CertificateWord.lanes 320 m 0 z [2])
    vals := vals.push (⟨mkConst id,refl nTy (mkConst id)⟩ : Index.Build.Value)
  let tc ← IO.monoMsNow
  let pred := mkApp (mkConst ``ColumnOK) s.matrix
  let out ← Index.Build.blockTable (name ++ `matrix) nTy pred vals 6
  IO.println s!"{name} {m} columns proposed in {tc-t} ms, checked in {(← IO.monoMsNow)-tc} ms"
  (← IO.getStdout).flush
  return out

def install (name : Name) (rear : Bool) (k : Nat) (s : State) (old proof : Expr) :
    CoreM Unit := do
  let n := count rear
  let b := bool rear
  let m ← table name (n+3) s
  let limit := nat (Charge.allowance (!rear))
  let fast := mkApp5 (mkConst ``bill) (nat n) (nat s.size) b s.near m.data
  -- Keep the bill inline so conversion matches the theorem syntactically.
  declare name costTy (mkApp5 (mkConst ``screen) (nat n) (nat k) limit old fast)
  let pr := mkAppN (mkConst ``finish) #[nat n,nat k,limit,b,s.blocks,nat s.size,
    s.near,s.matrix,m.data,old,reflTrue,reflTrue,proof,s.proof,m.proof]
  prove (name ++ `ok) (mkApp2 (mkConst ``Majorizes) old (mkConst name)) pr

def generate (rear : Bool) : CoreM Unit := do
  let name := root rear
  let k := cut rear
  let s ← prepare name rear k 0 (← strings rear).size
  install name rear k s (mkConst (Build.program rear)) (mkConst (programProof rear))

end TrackMidpoint.Energy.Generate
