module
public import TrackQuadrature.Constants
import all TrackQuadrature.Constants
@[expose] public section


namespace TrackQuadrature.Kernel
open Lean SPA
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

/-- Keeping individual points named avoids repeated comparisons of equal
dyadic endpoints inside the surrounding list recursors. -/
def namedList (ns t : Name) (xs : List Expr) : CoreM Expr := do
  let mut out := #[]
  for x in xs do
    let name := Name.num ns out.size
    putDef name (mkConst t) x
    out := out.push (mkConst name)
  return list t out.toList

def buildHeader (ns name : Name) (r : Trial) : CoreM Unit := do
  let row := mkConst name
  let a := mkApp (mkConst ``sample) row
  let x := sample r
  let w := expand x (r.k-1)
  let c := expand x r.k
  let pts := listType (mkConst ``Point)
  let warning := ns ++ `w
  let clause := ns ++ `c
  let rootsName := ns ++ `rs
  let hdr := ns ++ `hdr
  let base := mkApp (mkConst ``expand) a
  lit warning pts (mkApp base (nat (r.k-1))) (← namedList (ns ++ `warning) ``Point (w.map pointE))
  lit clause pts (mkApp base (nat r.k)) (← namedList (ns ++ `clause) ``Point (c.map pointE))
  let rs := roots w
  putDef rootsName (listType (mkConst ``B)) (← namedList (ns ++ `root) ``B (rs.map bE))
  let args := #[mkConst ``lnTwo,mkConst warning,mkConst clause,mkConst rootsName]
  let test := ns ++ `ready
  yes test (mkAppN (mkConst ``Fast.ready) args)
  let h := makeHeader B.twoLog w c rs
  let marks ← namedList (ns ++ `mark) ``M (h.ms.map mE)
  let code := mkApp5 (mkConst ``Header.mk) marks (bE h.ey) (bE h.ey2) (bE h.clause) (bE h.field)
  lit hdr (mkConst ``Header) (mkAppN (mkConst ``Fast.makeHeader) args) code

def buildModes (ns : Name) (hdr : Name) (r : Trial) (N : ℕ) : CoreM Unit := do
  let modes := ns ++ `modes
  let fs := ns ++ `fs
  let h := mkConst hdr
  let l := mkApp (mkConst ``Header.ms) h
  let xs := modesFor (rowData r).hdr.ms N
  lit modes (listType (mkConst ``Mode)) (mkApp2 (mkConst ``modesFor) l (nat N)) (modesE xs)
  compileRows fs xs
  let ty := mkApp3 (mkConst ``Linked) h (nat N) (mkConst fs)
  let pr := mkApp6 (mkConst ``linked) h (nat N) (mkConst modes) (mkConst fs)
    (mkConst (modes ++ `eq)) (mkConst (fs ++ `ok))
  prove (ns ++ `linked) ty pr

end TrackQuadrature.Kernel
