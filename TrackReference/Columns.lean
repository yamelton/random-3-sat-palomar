module
public import TrackReference.Grid
import all TrackReference.Grid
public import TrackReference.Scatter
import all TrackReference.Scatter
public import TrackReference.Proposals
import all TrackReference.Proposals
public import TrackReference.StatesMeta
import all TrackReference.StatesMeta
@[expose] public section


namespace TrackReference.Columns
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Packed
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def cut (L : Rule) (i n : ℕ) :=
  Cell.scatter den 66 64 ((L.drop i).take n)
def partialRows (L : Rule) (i : ℕ) :=
  Cell.summary den 66 64 (L.take i)

theorem start (L : Rule) : partialRows L 0 = List.replicate 65 0 := by rfl

theorem step (L : Rule) (i n : ℕ) (a b : List ℕ)
    (ha : partialRows L i = a) (hb : cut L i n = b) :
    partialRows L (i+n) = List.zipWith Nat.add a b := by
  rw [← ha,← hb,cut,Cell.scatter_eq,partialRows,List.take_add,Cell.summary_append]
  rfl

theorem finish (L : Rule) (n : ℕ) (a : List ℕ) (h : partialRows L n = a)
    (hn : L.length = n) : Cell.summary den 66 64 L = a := by
  rwa [partialRows,List.take_of_length_le hn.le] at h

def allowed (a b : List ℕ) :=
  decide (Cell.readSummary 66 (List.zipWith Nat.add a b) ≤ 10^16)

theorem verified (R : M) (i : ℕ) (a b : List ℕ)
    (hs : shape R = true) (hi : Nat.blt i W = true)
    (ha : Cell.summary den 66 64 (Grid.left i) = a)
    (hb : Cell.summary den 66 64 (Grid.right (row R i)) = b)
    (hc : allowed a b = true) :
    Grid.column R i = true :=
  Grid.column_ok R i a b hs (by rwa [Nat.blt_eq] at hi) ha hb (of_decide_eq_true hc)

open Lean

def batches (name : Name) (expr : Expr) (data : Rule) (batch : Nat) :
    CoreM (Expr × Expr) := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let mut i := 0
  let mut s := Array.replicate 65 0
  let mut witness := mkApp (mkConst `TrackReference.Columns.start) expr
  let size := data.length
  for _ in [0:size] do
    if i ≥ size then break
    let j := min batch (size-i)
    let ix := mkRawNatLit i
    let stepLen := mkRawNatLit j
    let key := Name.num name i
    let v := Proposals.vector den 66 64 ((data.drop i).take j)
    let y := mkApp3 (mkConst `TrackReference.Columns.cut) expr ix stepLen
    let term ← Proposals.verify key y v
    witness := mkApp7 (mkConst `TrackReference.Columns.step)
      expr ix stepLen (Proposals.lit s) (Proposals.lit v) witness term
    i := i+j
    s := Proposals.add s v
  let value := Proposals.lit s
  let n := mkRawNatLit size
  let proof := mkApp5 (mkConst `TrackReference.Columns.finish)
    expr n value witness (Packet.refl (mkConst `Nat) n)
  let summary := mkApp4 (mkConst `TrackReference.Cell.summary)
    (mkConst `ThreeSat.Reference.den) (mkRawNatLit 66) (mkRawNatLit 64) expr
  let done ← Packet.certify name (Proposals.eq Proposals.listTy summary value) proof
  Packet.note name t h
  return (value,done)

def column (basis key : Name) (i batch : Nat) (r : V) : CoreM Expr := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let R := mkConst `TrackReference.Input.table
  let ix := mkRawNatLit i
  let rawExpr := mkApp (mkConst `TrackReference.Grid.left) ix
  let vec := mkApp2 (mkConst `TrackReference.Packed.row) R ix
  let control := mkApp (mkConst `TrackReference.Grid.right) vec
  let (a,ha) ← batches (key ++ `raw) rawExpr (Grid.left i) batch
  let (b,hb) ← batches (key ++ `control) control (Grid.right r) batch
  let hc ← StatesMeta.truth (key ++ `cost) (mkApp2 (mkConst `TrackReference.Columns.allowed) a b)
  let hi := Packet.refl (mkConst `Bool) (mkConst `Bool.true)
  let proof := mkAppN (mkConst `TrackReference.Columns.verified)
    #[R,ix,a,b,mkConst (basis ++ `shape),hi,ha,hb,hc]
  let test := mkApp2 (mkConst `TrackReference.Grid.column) R ix
  let cert ← Packet.certify (key ++ `checked) (Packet.eq (mkConst `Bool) test (mkConst `Bool.true)) proof
  Packet.note key t h
  return cert

def run (basis name : Name) (batch : Nat) (first := 0) (last := 38) : CoreM Unit := do
  let values := (← StatesMeta.printed).toArray
  for i in [first:last] do
    let _ ← column basis (Name.num name i) i batch values[i]!

def all (family name : Name) : CoreM Unit := do
  let R := mkConst `TrackReference.Input.table
  let mut witness := mkApp (mkConst `TrackReference.Grid.start) R
  for i in [0:38] do
    let e := mkConst (Name.num family i ++ `checked)
    witness := mkApp4 (mkConst `TrackReference.Grid.extend) R (mkRawNatLit i) witness e
  let through := mkApp2 (mkConst `TrackReference.Grid.Through) R (mkRawNatLit 38)
  let _ ← Packet.certify name through witness

def finalChecks (states name : Name) (batch : Nat) : CoreM Unit := do
  let s := mkConst (states ++ `result)
  let acc := mkApp (mkConst `TrackReference.Packed.Data.acc) s
  let src ← StatesMeta.printed
  let r := src.map StatesMeta.poly
  let d := StatesMeta.debts src
  let mut st := StatesMeta.seed
  for k in [0:62] do
    st := StatesMeta.computeNext k d (StatesMeta.product r st.current) st
  let q := mkApp (mkConst `TrackReference.Grid.ruleOf) acc
  let _ ← batches (name ++ `acc) q (Grid.ruleOf st.acc) batch
  let oppositeExpr := mkConst `ThreeSat.Quadrature.opposite
  let _ ← batches (name ++ `fine) (mkApp oppositeExpr (mkConst `ThreeSat.Reference.fine))
    (opposite fine) batch
  let _ ← batches (name ++ `coarse) (mkApp oppositeExpr (mkConst `ThreeSat.Reference.coarse))
    (opposite coarse) batch

end TrackReference.Columns
