module
public import TrackBatch.CertificateWord
public import TrackGrams.PackedRow
import all TrackGrams.PackedRow
public import Lean
@[expose] public section


namespace TrackGrams.RowTable

open Lean

def singleton (x : PackedRow) : Nat → PackedRow := fun _ => x

def branch (k : Nat) (l r : Nat → PackedRow) : Nat → PackedRow :=
  fun i => cond (Nat.ble k i) (r i) (l i)

def Valid (m w a b : Nat) (t : Nat → PackedRow) :=
  ∀ i, a ≤ i → i < b → packedEval m (i/w) (i%w) 256 = t i

theorem single_valid (m w i : Nat) (v : PackedRow)
    (h : packedEval m (i/w) (i%w) 256 = v) :
    Valid m w i (i+1) (singleton v) := by
  intro j hj hk
  obtain rfl : j=i := by omega
  exact h

theorem branch_valid (m w a k b : Nat) (l r : Nat → PackedRow)
    (hl : Valid m w a k l) (hr : Valid m w k b r) :
    Valid m w a b (branch k l r) := by
  intro i hi hj
  unfold branch
  by_cases e : k ≤ i
  · rw [show Nat.ble k i=true by rw [Nat.ble_eq]; exact e]
    exact hr _ e hj
  rw [show Nat.ble k i=false from Bool.eq_false_iff.mpr (fun h => e (Nat.ble_eq.mp h))]
  exact hl _ hi (by omega)

structure Packet where
  tree : Expr
  proof : Expr

structure Spec where
  tag : Name
  m : Nat
  w : Nat

def Spec.row (p : Spec) (n j : Nat) := Name.num (Name.num (p.tag ++ `row) n) j

def Spec.eqName (p : Spec) (n j : Nat) := Name.num (Name.num (p.tag ++ `eq) n) j

def Spec.trees (p : Spec) (n : Nat) := Name.num (p.tag ++ `trees) n
def Spec.proofs (p : Spec) (n : Nat) := Name.num (p.tag ++ `proofs) n

def rowTy := mkConst `TrackGrams.PackedRow
/-- The order-256 orbit rows use one 640-bit slot per real interval.
Most lower endpoints need 480 signed bits and the width fits in 160.
The two wide naturals are recovered before the original equality check. -/
def slots := TrackBatch.CertificateWord.ones 640 256

def base := Nat.mul (Nat.sub bias640 (2^479)) slots

def bounds (rl rh il ih low delta : Nat) : PackedRow :=
  ⟨rl,rh,il,ih,low,Nat.add low delta⟩

def expand (rl rh il ih x : Nat) : PackedRow :=
  let lo := Nat.land x (Nat.mul (2^480-1) slots)
  let delta := Nat.land (Nat.shiftRight x 480) (Nat.mul (2^160-1) slots)
  bounds rl rh il ih (Nat.add lo base) delta

def rowTerm (y : PackedRow) : Expr := Id.run do
  let a := mkRawNatLit y.rl
  let b := mkRawNatLit y.rh
  let c := mkRawNatLit y.il
  let d := mkRawNatLit y.ih
  let delta := y.hs - y.ls
  let x := (y.ls - base) ||| (delta <<< 480)
  let z := expand y.rl y.rh y.il y.ih x
  if z.ls == y.ls && z.hs == y.hs then
    return mkApp5 (mkConst ``expand) a b c d (TrackBatch.CertificateWord.encode x)
  if y.ls ≤ y.hs then
    return mkApp6 (mkConst ``bounds) a b c d (TrackBatch.CertificateWord.encode y.ls)
      (TrackBatch.CertificateWord.lanes 640 256 0 delta [4,3,2])
  return mkApp6 (mkConst ``PackedRow.mk) a b c d (TrackBatch.CertificateWord.encode y.ls)
    (TrackBatch.CertificateWord.encode y.hs)

/-- Read the checked data for use in subsequent proposals. -/
def readRow (e : Expr) : CoreM PackedRow := do
  let read := TrackBatch.CertificateWord.read
  if e.isAppOfArity ``expand 5 then
    let #[a,b,c,d,x] := e.getAppArgs | throwError "expected packed orbit row"
    return expand (← read a) (← read b) (← read c) (← read d) (← read x)
  let #[a,b,c,d,l,h] := e.getAppArgs | throwError "expected six orbit fields"
  let f ← if e.isAppOfArity ``bounds 6 then pure bounds
    else if e.isAppOfArity ``PackedRow.mk 6 then pure PackedRow.mk
    else throwError "unknown orbit row encoding"
  return f (← read a) (← read b) (← read c) (← read d) (← read l) (← read h)

def defeq (name : Name) (type value : Expr) : CoreM Unit := do
  addDecl (.defnDecl {name,levelParams:=[],type,value,hints:=.regular 1,safety:=.safe})

def prove (name : Name) (type value : Expr) : CoreM Unit := do
  addDecl (.thmDecl {name,levelParams:=[],type,value})

def Spec.leaf (p : Spec) (i : Nat) : CoreM Packet := do
  let n := i/p.w
  let j := i%p.w
  let v := packedEval p.m n j 256
  let lhs := mkApp4 (mkConst `TrackGrams.packedEval) (mkRawNatLit p.m) (mkRawNatLit n)
    (mkRawNatLit j) (mkRawNatLit 256)
  let name := p.row n j
  defeq name rowTy (rowTerm v)
  let rhs := mkConst name
  let eq := mkApp3 (mkConst `Eq [.succ .zero]) rowTy lhs rhs
  let pr := mkApp2 (mkConst `Eq.refl [.succ .zero]) rowTy rhs
  prove (p.eqName n j) eq pr
  return ⟨mkApp (mkConst `TrackGrams.RowTable.singleton) rhs,
    mkApp5 (mkConst `TrackGrams.RowTable.single_valid) (mkRawNatLit p.m) (mkRawNatLit p.w)
      (mkRawNatLit i) rhs (mkConst (p.eqName n j))⟩

def Spec.join (p : Spec) (a k b : Nat) (l r : Packet) : Packet :=
  let f := mkApp3 (mkConst `TrackGrams.RowTable.branch) (mkRawNatLit k) l.tree r.tree
  let h := mkApp9 (mkConst `TrackGrams.RowTable.branch_valid) (mkRawNatLit p.m)
    (mkRawNatLit p.w) (mkRawNatLit a) (mkRawNatLit k) (mkRawNatLit b) l.tree r.tree l.proof r.proof
  ⟨f,h⟩

partial def build (p : Spec) (a b : Nat) : CoreM Packet := do
  if b ≤ a+1 then return ← p.leaf a
  let k := (a+b)/2
  return p.join a k b (← build p a k) (← build p k b)

def Spec.register (p : Spec) (a b : Nat) (name theoremName : Name) (chunk : Packet) :
    CoreM Unit := do
  defeq name (← mkArrow (mkConst `Nat) rowTy) chunk.tree
  let type := mkApp5 (mkConst `TrackGrams.RowTable.Valid) (mkRawNatLit p.m)
    (mkRawNatLit p.w) (mkRawNatLit a) (mkRawNatLit b) (mkConst name)
  prove theoremName type chunk.proof

def Spec.group (p : Spec) (n : Nat) : CoreM Unit := do
  let st ← IO.monoMsNow
  let a := n*p.w
  let b := a+p.w
  let chunk ← build p a b
  p.register a b (p.trees n) (p.proofs n) chunk
  IO.println s!"{p.tag} mode {n}, {p.w} rows, {(← IO.monoMsNow)-st} ms."

partial def gather (p : Spec) (a b : Nat) : CoreM Packet := do
  if b ≤ a+1 then
    return ⟨mkConst (p.trees a),mkConst (p.proofs a)⟩
  let k := (a+b)/2
  return p.join (a*p.w) (k*p.w) (b*p.w) (← gather p a k) (← gather p k b)

def Spec.finish (p : Spec) (count : Nat) : CoreM Unit := do
  let chunk ← gather p 0 count
  p.register 0 (count*p.w) (p.tag ++ `table) (p.tag ++ `valid) chunk

def orbit : Spec := ⟨`TrackGrams.OrbitData,1,513⟩
def gram : Spec := ⟨`TrackGrams.GramData,8,769⟩

end TrackGrams.RowTable
