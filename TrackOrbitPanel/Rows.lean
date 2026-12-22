module
public import Lean
@[expose] public section


/-! Building a checked table. A leaf has a closed value and a proof that
its check returned true. Each internal branch combines two universal
statements, so a client can use the result at a symbolic index. -/
namespace OrbitPanel.Rows
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {α : Type}

def At (test : Nat → α → Bool) (start stop : Nat) (f : Nat → α) : Prop :=
  ∀ i, start≤i → i<stop → test i (f i)=true

def single (x : α) : Nat → α := fun _ => x
def branch (k : Nat) (l r : Nat → α) : Nat → α :=
  fun i => bif Nat.ble k i then r i else l i

theorem leafOk (test : Nat → α → Bool) (i : Nat) (x : α) (h : test i x=true) :
    At test i (i+1) (single x) := by
  intro j hj hk
  obtain rfl : j=i := by omega
  exact h

theorem joinOk (test : Nat → α → Bool) (a k b : Nat) (l r : Nat → α)
    (hl : At test a k l) (hr : At test k b r) : At test a b (branch k l r) := by
  intro i hi hj
  unfold branch
  by_cases e : k≤i
  · rw [show Nat.ble k i=true by rw [Nat.ble_eq]; exact e]
    exact hr _ e hj
  · rw [show Nat.ble k i=false from Bool.eq_false_iff.mpr (fun h => e (Nat.ble_eq.mp h))]
    exact hl _ hi (by omega)

structure Row where
  tree : Expr
  proof : Expr
  deriving Inhabited

structure Spec where
  tag : Name
  type : Expr
  test : Expr

def field (tag : Name) (i : Nat) := Name.num (tag ++ `field) i
def witness (tag : Name) (i : Nat) := Name.num (tag ++ `checked) i
def treeName (tag : Name) (a b : Nat) := Name.num (Name.num (tag ++ `tree) a) b
def proofName (tag : Name) (a b : Nat) := Name.num (Name.num (tag ++ `proof) a) b

def define (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl {name,levelParams:=[],type,value,hints:=.regular 1,safety:=.safe})

def prove (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name,levelParams:=[],type,value})

def check (name : Name) (test : Expr) : CoreM Unit := do
  let b := mkConst `Bool
  let y := mkConst `Bool.true
  prove name (mkApp3 (mkConst `Eq [.succ .zero]) b test y)
    (mkApp2 (mkConst `Eq.refl [.succ .zero]) b y)

def Spec.leaf (s : Spec) (i : Nat) (value : Expr) : CoreM Row := do
  let name := field s.tag i
  let proof := witness s.tag i
  let n := mkRawNatLit i
  define name s.type value
  check proof (mkApp2 s.test n (mkConst name))
  return ⟨mkApp2 (mkConst `OrbitPanel.Rows.single) s.type (mkConst name),
    mkApp5 (mkConst `OrbitPanel.Rows.leafOk) s.type s.test n (mkConst name) (mkConst proof)⟩

def Spec.join (s : Spec) (a k b : Nat) (l r : Row) : Row :=
  ⟨mkApp4 (mkConst `OrbitPanel.Rows.branch) s.type (mkRawNatLit k) l.tree r.tree,
    mkApp9 (mkConst `OrbitPanel.Rows.joinOk) s.type s.test (mkRawNatLit a)
      (mkRawNatLit k) (mkRawNatLit b) l.tree r.tree l.proof r.proof⟩

def Spec.save (s : Spec) (a b : Nat) (row : Row) (name theoremName : Name) : CoreM Unit := do
  define name (← mkArrow (mkConst `Nat) s.type) row.tree
  let claim := mkApp5 (mkConst `OrbitPanel.Rows.At) s.type s.test
    (mkRawNatLit a) (mkRawNatLit b) (mkConst name)
  prove theoremName claim row.proof

partial def build (s : Spec) (quote : Nat → Expr) (a b : Nat) : CoreM Row := do
  if b≤a+1 then return ← s.leaf a (quote a)
  let k := (a+b)/2
  return s.join a k b (← build s quote a k) (← build s quote k b)

def timed {β : Type} (message : String) (m : CoreM β) : CoreM β := do
  let t ← IO.monoMsNow
  let result ← m
  IO.println s!"{message} in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush
  return result

def Spec.part (s : Spec) (quote : Nat → Expr) (start stop : Nat) : CoreM Unit :=
  timed s!"{s.tag} [{start}, {stop})" do
    let row ← build s quote start stop
    s.save start stop row (treeName s.tag start stop) (proofName s.tag start stop)

partial def merge (s : Spec) (cut : Nat → Nat) (a b : Nat) : Row :=
  if b≤a+1 then
    ⟨mkConst (treeName s.tag (cut a) (cut b)),mkConst (proofName s.tag (cut a) (cut b))⟩
  else
    let k := (a+b)/2
    s.join (cut a) (cut k) (cut b) (merge s cut a k) (merge s cut k b)

def Spec.complete (s : Spec) (cut : Nat → Nat) (n : Nat) : CoreM Unit := do
  s.save (cut 0) (cut n) (merge s cut 0 n) (s.tag ++ `table) (s.tag ++ `valid)

def Spec.range (s : Spec) (quote : Nat → Expr) (cut : Nat → Nat) (count : Nat) : CoreM Unit := do
  for i in [:count] do s.part quote (cut i) (cut (i+1))
  s.complete cut count

def readField (env : Environment) (tag : Name) (i : Nat) : CoreM Expr := do
  let name := field tag i
  let some (.defnInfo d) := env.find? name | throwError "Missing value {name}"
  return d.value

def readNat (t : Expr) : CoreM Nat := do
  let .lit (.natVal n) := t | throwError "Expected a natural numeral"
  return n

def readAll {β : Type} (tag : Name) (n : Nat) (decode : Expr → CoreM β) : CoreM (Array β) := do
  let env ← getEnv
  let mut out := #[]
  for i in [:n] do out := out.push (← decode (← readField env tag i))
  return out

end OrbitPanel.Rows

