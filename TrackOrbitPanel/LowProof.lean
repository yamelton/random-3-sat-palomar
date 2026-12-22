module
public import TrackOrbitPanel.BasisData
import all TrackOrbitPanel.BasisData
public import TrackOrbitPanel.Low
import all TrackOrbitPanel.Low
@[expose] public section


namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def collectBand (x : R) : Band :=
  ⟨(x.l.addN (repeated 64)).nat,(x.h.addN (repeated 64)).nat⟩

def lowCandidate (b : Basis) (i : ℕ) : LowRow :=
  let n := i/65
  let j := i%65
  let p := b.rows n j
  let s := scatterAll b.t p 256
  ⟨collectBand s.a,collectBand s.c,Band.capture 64 (weighted b n j),(tailWord p).nat⟩

def LowRow.term (u : LowRow) :=
  mkApp4 (mkConst `OrbitPanel.LowRow.mk) u.a.term u.c.term u.w.term (mkRawNatLit u.tail)

def LowRow.read (e : Expr) : CoreM LowRow := do
  let #[a,c,w,t] := e.getAppArgs | throwError "Bad low row"
  return ⟨← Band.read a,← Band.read c,← Band.read w,← Rows.readNat t⟩

def lowSpec : Rows.Spec :=
  ⟨`OrbitPanel.LowRows,mkConst `OrbitPanel.LowRow,
    mkApp (mkConst `OrbitPanel.LowRow.test) (mkConst `OrbitPanel.basis)⟩

def proveLow (start stop : ℕ) : CoreM Unit := do
  let b ← basisRead (start/65) ((stop+64)/65)
  for n in [start/65:(stop+64)/65] do
    lowSpec.part (fun i => (lowCandidate b i).term)
      (max start (65*n)) (min stop (65*(n+1)))

end OrbitPanel
