module
public import TrackPanels.Proofs
import all TrackPanels.Proofs
public import TrackOrbitPanel.SegmentData
import all TrackOrbitPanel.SegmentData
public import TrackGrams.CellBound
import all TrackGrams.CellBound
public import TrackGrams.Table
import all TrackGrams.Table
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Panel where
  low : ℕ
  high : ℕ

def Panel.lower (p : Panel) (j : ℕ) := point (digit p.low j)
def Panel.upper (p : Panel) (j : ℕ) := point (digit p.high j)

def Panel.k (p : ℕ) : ℕ := if p<4 then 3 else 4
def Panel.start (p : ℕ) : ℕ := if p<4 then p*10 else p-4
def Panel.index (k i : ℕ) := if k=3 then i/10 else i+4

def pointTest (x : I) (m : ℕ) := decide (x.lo=m ∧ x.hi=m)

def panelCheck (p : ℕ) (u : Panel) : Bool :=
  let k := Panel.k p
  let a := TrackPanels.hull k (Panel.start p)
  testAll 256 (fun j =>
    let v := interpolated a (OrbitPanel.tables.seg j).read
    pointTest (lowerPt v) (digit u.low j) &&
    pointTest (upperPt (TrackPanels.capHead (inverseCap k) (j+1) v)) (digit u.high j))

def proposePanel (p : ℕ) : Panel :=
  let k := Panel.k p
  let a := TrackPanels.hull k (Panel.start p)
  ⟨candidate 256 (fun j => (TrackPanels.bottom a j).lo.toNat),
   candidate 256 (fun j => (TrackPanels.top k a j).hi.toNat)⟩

namespace PanelData
open Lean

def plan : Table.Plan :=
  ⟨`TrackGrams.PanelRows,mkConst `TrackGrams.Panel,mkConst `TrackGrams.panelCheck⟩

def make (i : Nat) : CoreM Expr := do
  let v := proposePanel i
  unless panelCheck i v do throwError s!"Panel proposal {i} failed"
  return mkApp2 (mkConst `TrackGrams.Panel.mk) (mkRawNatLit v.low) (mkRawNatLit v.high)

end PanelData
end TrackGrams
