module
public import TrackOrbitPanel.Gamma
import all TrackOrbitPanel.Gamma
public import TrackOrbitPanel.Rows
import all TrackOrbitPanel.Rows
@[expose] public section


/-! Exact packed vectors of fine-grid endpoints, with bias 2^511. -/
namespace OrbitPanel
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Band where
  l : ℕ
  h : ℕ
  deriving Inhabited, Repr

namespace Band
def radix := Nat.pow 2 512
def offset := Nat.pow 2 511

def get (b : Band) (i : ℕ) : R :=
  ⟨⟨lane 512 b.l i,offset⟩,⟨lane 512 b.h i,offset⟩⟩

def same (b : Band) (n : ℕ) (f : Vec) : Bool :=
  all n fun i => (b.get i).same (f i)

theorem same_eq {b : Band} {n : ℕ} {f : Vec} (e : b.same n f=true)
    {i : ℕ} (hi : i<n) : (b.get i).asI=(f i).asI := by
  simp only [same,all_iff,R.same_iff] at e
  exact e i hi

/-- Only proposes witnesses. Theorems use the kernel comparison above. -/
def capture (n : ℕ) (f : Vec) : Band :=
  iter n ⟨0,0⟩ fun i s =>
    let v := f i
    let bits := Nat.mul 512 i
    ⟨Nat.add s.l (Nat.shiftLeft (v.l.addN offset).nat bits),
     Nat.add s.h (Nat.shiftLeft (v.h.addN offset).nat bits)⟩

open Lean
def term (b : Band) := mkApp2 (mkConst `OrbitPanel.Band.mk) (mkRawNatLit b.l) (mkRawNatLit b.h)
def read (e : Expr) : CoreM Band := do
  let #[l,h] := e.getAppArgs | throwError "expected two endpoint fields"
  return ⟨← Rows.readNat l,← Rows.readNat h⟩

end Band

def gaussTest (q : Scalars) (j : ℕ) (b : Band) := b.same 19 (gauss q j)
def gaussLine (q : Scalars) (j : ℕ) := Band.capture 19 (gauss q j)
def gaussian (p : ℕ → Band) (n j : ℕ) := (p j).get n

theorem gaussian_eq {q : Scalars} (hq : q.Exact) {p : ℕ → Band}
    (hv : Rows.At (gaussTest q) 0 513 p) {n j : ℕ} (hn : n<19) (hj : j<513) :
    (gaussian p n j).asI=overNat (TrackGrams.g n j) (if j=0 then 32 else 16) := by
  have t : (p j).same 19 (gauss q j)=true := hv j (Nat.zero_le _) hj
  exact (Band.same_eq t hn).trans (gauss_eq hq hj n)

end OrbitPanel
