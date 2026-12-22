module
public import TrackGrams.RowTable
import all TrackGrams.RowTable
@[expose] public section


/- Balanced tables of witnesses checked by kernel conversion.
   Candidate generation is outside the proof. -/
namespace TrackGrams.Table

open Lean

def singleton (α : Type) (x : α) : Nat → α := fun _ => x

def branch (α : Type) (k : Nat) (l r : Nat → α) : Nat → α :=
  fun i => cond (Nat.ble k i) (r i) (l i)

def Valid (α : Type) (test : Nat → α → Bool) (a b : Nat) (t : Nat → α) :=
  ∀ i, a ≤ i → i < b → test i (t i) = true

theorem single_valid (α : Type) (test : Nat → α → Bool) (i : Nat) (v : α)
    (h : test i v = true) :
    Valid α test i (i+1) (singleton α v) := by
  intro j hj hk
  obtain rfl : j=i := by omega
  exact h

theorem branch_valid (α : Type) (test : Nat → α → Bool) (a k b : Nat) (l r : Nat → α)
    (hl : Valid α test a k l) (hr : Valid α test k b r) :
    Valid α test a b (branch α k l r) := by
  intro i hi hj
  unfold branch
  by_cases e : k ≤ i
  · rw [show Nat.ble k i=true by rw [Nat.ble_eq]; exact e]
    exact hr _ e hj
  rw [show Nat.ble k i=false from Bool.eq_false_iff.mpr (fun h => e (Nat.ble_eq.mp h))]
  exact hl _ hi (by omega)

structure Plan where
  tag : Name
  type : Expr
  test : Expr

abbrev Packet := RowTable.Packet

def Plan.valueKey (p : Plan) (i : Nat) := Name.num (p.tag ++ `value) i
def Plan.testKey (p : Plan) (i : Nat) := Name.num (p.tag ++ `ok) i
def Plan.treeKey (p : Plan) (i : Nat) := Name.num (p.tag ++ `trees) i
def Plan.proofKey (p : Plan) (i : Nat) := Name.num (p.tag ++ `proofs) i

def yes (t : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) t (mkConst `Bool.true)

def reflTrue := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.true)

/-- The only numerical check is this ordinary theorem with proof `rfl`. -/
def Plan.leaf (p : Plan) (i : Nat) (v : Expr) : CoreM Packet := do
  let name := p.valueKey i
  RowTable.defeq name p.type v
  let val := mkConst name
  let lhs := mkApp2 p.test (mkRawNatLit i) val
  RowTable.prove (p.testKey i) (yes lhs) reflTrue
  return ⟨mkApp2 (mkConst `TrackGrams.Table.singleton) p.type val,
    mkApp5 (mkConst `TrackGrams.Table.single_valid) p.type p.test
      (mkRawNatLit i) val (mkConst (p.testKey i))⟩

def Plan.join (p : Plan) (a k b : Nat) (l r : Packet) : Packet :=
  let f := mkApp4 (mkConst `TrackGrams.Table.branch) p.type (mkRawNatLit k) l.tree r.tree
  let h := mkApp9 (mkConst `TrackGrams.Table.branch_valid) p.type p.test
    (mkRawNatLit a) (mkRawNatLit k) (mkRawNatLit b) l.tree r.tree l.proof r.proof
  ⟨f,h⟩

partial def build (p : Plan) (make : Nat → CoreM Expr) (a b : Nat) : CoreM Packet := do
  if b ≤ a+1 then return ← p.leaf a (← make a)
  let k := (a+b)/2
  return p.join a k b (← build p make a k) (← build p make k b)

def Plan.register (p : Plan) (a b : Nat) (name theoremName : Name) (chunk : Packet) :
    CoreM Unit := do
  RowTable.defeq name (← mkArrow (mkConst `Nat) p.type) chunk.tree
  let type := mkApp5 (mkConst `TrackGrams.Table.Valid) p.type p.test
    (mkRawNatLit a) (mkRawNatLit b) (mkConst name)
  RowTable.prove theoremName type chunk.proof

def Plan.group (p : Plan) (make : Nat → CoreM Expr) (a b : Nat) : CoreM Unit := do
  let st ← IO.monoMsNow
  let chunk ← build p make a b
  p.register a b (p.treeKey a) (p.proofKey a) chunk
  IO.println s!"{p.tag} [{a},{b}) {(← IO.monoMsNow)-st} ms."

partial def gather (p : Plan) (a b : Nat) (cuts : List Nat) : CoreM Packet := do
  if cuts.isEmpty then
    return ⟨mkConst (p.treeKey a),mkConst (p.proofKey a)⟩
  let i := cuts.length/2
  let k := cuts[i]!
  return p.join a k b (← gather p a k (cuts.take i)) (← gather p k b (cuts.drop (i+1)))

def Plan.finish (p : Plan) (a b : Nat) (cuts : List Nat) : CoreM Unit := do
  let chunk ← gather p a b cuts
  p.register a b (p.tag ++ `table) (p.tag ++ `valid) chunk

def Plan.all (p : Plan) (make : Nat → CoreM Expr) (count : Nat) : CoreM Unit := do
  let st ← IO.monoMsNow
  let chunk ← build p make 0 count
  p.register 0 count (p.tag ++ `table) (p.tag ++ `valid) chunk
  IO.println s!"{p.tag} [{0},{count}) {(← IO.monoMsNow)-st} ms."

end TrackGrams.Table
