module
public import TrackPanels.Loops
import all TrackPanels.Loops
@[expose] public section


/-! A small input predicate on the printed integer data. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open PanelChecks (Panel Panels)
open SurveyPropagation.TrialLaw (Face panelFaces)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def offset (k : ℕ) := if k=3 then 2100 else 145440
def step (k : ℕ) := if k=3 then 1 else 2001
def dens (k : ℕ) := if k=3 then 500 else 16000
def count (k : ℕ) := if k=3 then 40 else 16
def num (k i : ℕ) := offset k+step k*i

def data (k : ℕ) := (PanelChecks.loadPanels k).toOption.getD ⟨0,#[],#[]⟩
def row (k i : ℕ) := (data k).panels[i]!
def D : ℕ := 10^9
def lo (p : Panel) (j : ℕ) := rat p.lower[j]! D
def hi (p : Panel) (j : ℕ) := rat p.upper[j]! D
def outside (p : Panel) (j : ℕ) : I := ⟨(lo p j).lo,(hi p j).hi⟩
def inside (p : Panel) (j : ℕ) : I := ⟨(lo p j).hi,(hi p j).lo⟩
def outer (p : Panel) : Box := Array.ofFn fun j : Fin 64 => outside p j
def innerBox (p : Panel) : Box := Array.ofFn fun j : Fin 64 => inside p j
def endpoint (k i : ℕ) := rat (num k i) (dens k)
def domain (k i : ℕ) : Domain :=
  ⟨k,i+1,endpoint k i,endpoint k (i+1),outer (row k i),innerBox (row k i),(row k i).entry⟩
def domains (k : ℕ) := Array.ofFn fun i : Fin (count k) => domain k i
def faces (k i : ℕ) : Array Face :=
  (Array.range 64).map fun j => (orders[j]!, (row k i).lower[j]!, (row k i).upper[j]!)

def checks (k i : ℕ) : Bool :=
  let p := row k i
  rowHead p k D (num k i) (num k i+step k) (dens k) &&
    rowEnd k p #[outside p 0] && (List.range 64).all (rowOK p D) &&
    decide (0≤(toGrid (scale (endpoints (endpoint k i) (endpoint k (i+1))) k)).lo)

def seed (k : ℕ) :=
  familyOK (data k) (count k) && (List.range (count k)).all (checks k)

structure Valid (k : ℕ) : Prop where
  small : k=3 ∨ k=4
  test : seed k=true

end TrackPanels
