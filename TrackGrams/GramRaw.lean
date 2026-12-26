module
public import TrackBatch.CertificateWord
public import TrackGrams.Table
import all TrackGrams.Table
@[expose] public section


/- The interval proof only consumes the upper real coefficients and
   the final norm. Keep those data and a square-root witness per node. -/
namespace TrackGrams

def fineOne : Nat := Nat.pow 2 384

def squareUp (x : Nat) := Nat.shiftRight (Nat.add (Nat.mul x x) (Nat.sub fineOne 1)) 384

def endpointMag (l u : Nat) := Nat.max (Nat.sub bias640 l) (Nat.sub u bias640)

def tailRadicand (s : PackedRow) :=
  Nat.shiftLeft (Nat.add (squareUp (endpointMag s.rl s.rh)) (squareUp (endpointMag s.il s.ih))) 384

structure RawNode where
  re : Nat
  root : Nat

def acceptsRaw (i : Nat) (v : RawNode) : Bool :=
  let s := packedEval 8 (Nat.div i 769) (Nat.mod i 769) 256
  let z := tailRadicand s
  Nat.beq s.hs v.re &&
    Nat.ble (Nat.mul v.root v.root) z &&
    Nat.ble (Nat.add z 1) (Nat.mul (Nat.add v.root 1) (Nat.add v.root 1))

/-- Proposal only. The kernel checks both sides of the square-root inequality. -/
def proposeRoot (n : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat) (2^(n.log2/2+1))
    (fun _ x => min x ((x+n/x)/2)) 18

def proposeNode (i : Nat) : RawNode :=
  let s := packedEval 8 (i/769) (i%769) 256
  ⟨s.hs,proposeRoot (tailRadicand s)⟩

namespace GramTable
open Lean

def plan : Table.Plan :=
  ⟨`TrackGrams.GramData,mkConst `TrackGrams.RawNode,mkConst `TrackGrams.acceptsRaw⟩

def make (i : Nat) : CoreM Expr := do
  let v := proposeNode i
  return mkApp2 (mkConst `TrackGrams.RawNode.mk) (TrackBatch.CertificateWord.encode v.re) (mkRawNatLit v.root)

end GramTable
end TrackGrams
