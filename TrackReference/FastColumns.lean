module
public import TrackReference.Columns
import all TrackReference.Columns
public import TrackReference.Levels
import all TrackReference.Levels
public import TrackReference.Triangle
import all TrackReference.Triangle
@[expose] public section


namespace TrackReference.FastColumns
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation Packed
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

def scale (i : ℕ) (Q : Rule) := Triangle.scaled (read nodes i) Q

theorem verify (R : M) (i : ℕ) (D U : Rule) (a b c : List ℕ)
    (hs : shape R = true) (hi : Nat.blt i W = true)
    (hd : Triangle.diag atoms = D) (hu : Triangle.upper atoms = U)
    (ha : Cell.summary den 66 64 (scale i D) = a)
    (hb : Cell.summary den 66 64 (scale i U) = b)
    (hc : Levels.blocks 54 (row R i) = c)
    (he : Columns.allowed (Triangle.twice a b) c = true) :
    Grid.column R i = true := by
  refine Columns.verified R i _ _ hs hi ?_ ?_ he
  · rw [Grid.left,Triangle.raw_split,hd,hu]
    exact congrArg₂ Triangle.twice ha hb
  · have hl := ((shape_sound hs).2 i (Nat.blt_eq.mp hi)).1
    rw [Levels.control _ hl,hc]

open Lean

def declareRule (name : Name) (function : Expr) (L : Rule) : CoreM Unit := do
  let pair := mkConst `ThreeSat.Quadrature.Point
  let rule := mkConst `ThreeSat.Quadrature.Rule
  let points := L.toArray.map fun p =>
    mkApp4 (mkConst `Prod.mk [.zero,.zero]) Packet.ints Packet.ints
      (Packet.sint p.1) (Packet.sint p.2)
  let A ← Packet.define name rule (Packet.asList pair points)
  let expr := mkApp function (mkConst `ThreeSat.Reference.atoms)
  let _ ← Packet.certify (name ++ `ok) (Packet.eq rule expr A) (Packet.refl rule A)

def prepare (name : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  declareRule (name ++ `diagonal) (mkConst `TrackReference.Triangle.diag) (Triangle.diag atoms)
  declareRule (name ++ `upper) (mkConst `TrackReference.Triangle.upper) (Triangle.upper atoms)
  Packet.note name t h

def column (basis family key : Name) (i batch : Nat) (r : V) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let R := mkConst `TrackReference.Input.table
  let ix := mkRawNatLit i
  let D := mkConst (family ++ `diagonal)
  let U := mkConst (family ++ `upper)
  let raw := mkApp (mkConst `TrackReference.FastColumns.scale) ix
  let (a,ha) ← Columns.batches (key ++ `self) (mkApp raw D) (scale i (Triangle.diag atoms)) batch
  let (b,hb) ← Columns.batches (key ++ `edge) (mkApp raw U) (scale i (Triangle.upper atoms)) batch
  let vec := mkApp2 (mkConst `TrackReference.Packed.row) R ix
  let ctrl := mkApp2 (mkConst `TrackReference.Levels.blocks) (mkRawNatLit 54) vec
  let values := Proposals.vector den 66 64 (Grid.right r)
  let c := Proposals.lit values
  let hc ← Proposals.verify (key ++ `control) ctrl values
  Packet.note (key ++ `subtotals) t h
  let merged := mkApp2 (mkConst `TrackReference.Triangle.twice) a b
  let test := mkApp2 (mkConst `TrackReference.Columns.allowed) merged c
  let he ← StatesMeta.truth (key ++ `cost) test
  let hi := Packet.refl (mkConst `Bool) (mkConst `Bool.true)
  let proof := mkAppN (mkConst `TrackReference.FastColumns.verify)
    #[R,ix,D,U,a,b,c,mkConst (basis ++ `shape),hi,mkConst (family ++ `diagonal.ok),
      mkConst (family ++ `upper.ok),ha,hb,hc,he]
  let goal := mkApp2 (mkConst `TrackReference.Grid.column) R ix
  let _ ← Packet.certify (key ++ `checked) (Packet.eq (mkConst `Bool) goal (mkConst `Bool.true)) proof
  Packet.note key t h

def run (basis family name : Name) (batch first last : Nat) : CoreM Unit := do
  let values := (← StatesMeta.printed).toArray
  for i in [first:last] do
    column basis family (Name.num name i) i batch values[i]!

end TrackReference.FastColumns
