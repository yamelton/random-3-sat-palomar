module
public import TrackReference.WindowCodec
import all TrackReference.WindowCodec
public meta import TrackReference.WindowCodec
@[expose] public section


namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Moment
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace Build
open Lean TrackPower.Moment.Generate

def nodeLit (m : Mark) :=
  mkApp3 (mkConst `TrackReference.Windows.Node.mk) (mkRawNatLit m.degree)
    (mkRawNatLit m.coeff.toNat) (mkRawNatLit m.angle.toNat)

def nodes (name : Name) (front : Bool) : CoreM Unit := do
  let ty := mkConst `TrackReference.Windows.Node
  let elt := mkConst `ThreeSat.Packet.Mark
  let L := if front then left.toList else right.toList
  constant name (listTy ty) (literal ty nodeLit L)
  let rhs := mkApp4 (mkConst `List.map [.zero,.zero]) ty elt
    (mkConst `TrackReference.Windows.Node.val) (mkConst name)
  verify (name ++ `ok) (listTy elt) (leftList front) rhs

def sheet (s : Sheet) :=
  mkApp3 (mkConst `TrackReference.Windows.Sheet.mk)
    (mkRawNatLit s.mid) (mkRawNatLit s.err)
    (mkConst (if s.ok then `Bool.true else `Bool.false))

def generate : CoreM Unit := do
  nodes `TrackReference.Windows.leftNodes true
  nodes `TrackReference.Windows.rightNodes false
  let ty := mkConst `TrackReference.Windows.Sheet
  let p := `TrackReference.Windows.polar
  constant p ty (sheet (encode (line cols pole)))
  let f := mkConst `TrackReference.Windows.encode
  verify (p ++ `ok) ty (mkApp f (mkConst `TrackPower.Moment.P)) (mkConst p)
  let a := listTy (mkConst `TrackPower.Moment.Ends)
  literalMap `TrackReference.Windows.sheets a ty f (mkConst `TrackPower.Moment.T)
    sheet encode (rows.map (line cols)) 8

end Build

run_cmd Lean.Elab.Command.liftCoreM <| Build.generate

noncomputable def n (i : ℕ) := kth leftNodes i
noncomputable def m (j : ℕ) := kth rightNodes j
noncomputable def p (pol : Bool) (i j : ℕ) : ℕ × ℕ := unpack (if pol then polar else kth sheets i) j

theorem readN (i : ℕ) : Packet.read left i = (n i).val :=
  node_at _ _ _ leftNodes.ok

theorem readM (j : ℕ) : Packet.read right j = (m j).val :=
  node_at _ _ _ rightNodes.ok

theorem initial_eq : ThreeSat.Window.Seed.initial = restore P T :=
  TrackPower.Moment.data_eq

theorem prior_eq (pol : Bool) (i j : ℕ) (hi : i < 166) (hj : j < 91) :
    Prior.readAt ThreeSat.Window.Seed.initial pol i j =
      ⟨(p pol i j).1,(p pol i j).2⟩ := by
  rw [initial_eq]
  cases pol with
  | false =>
    exact diagonal_eq P T sheets hi hj sheets.ok (by decide +kernel) (by decide +kernel)
  | true =>
    have h : (encode P).ok = true := by rw [polar.ok]; decide +kernel
    have e := unpack_eq P j hj h
    rw [polar.ok] at e
    exact e

#print axioms TrackReference.Windows.prior_eq

end TrackReference.Windows
