module
import all Init.Data.Array.Basic
import all Init.Data.Range.Basic
public import TrackOrbitPanel.Segments
import all TrackOrbitPanel.Segments
public meta import TrackOrbitPanel.Segments
public import TrackOrbitPanel.Emit
import all TrackOrbitPanel.Emit
public meta import TrackOrbitPanel.Emit
public import TrackGrams.DataPrep
import all TrackGrams.DataPrep
public meta import TrackGrams.DataPrep
@[expose] public section


/-! Exact interpolation data. As in the matrix preparation, proof
irrelevance allows evaluation using an explicit accessibility witness. -/
namespace OrbitPanel
open Lean SPA SPA.Global SPA.ThreeBox
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private meta def quoteSeg (v : Interp) : Expr :=
  let c := mkApp2 (mkConst `OrbitPanel.R.positive)
    (mkRawNatLit v.curvature.lo.toNat) (mkRawNatLit v.curvature.hi.toNat)
  mkAppN (mkConst `OrbitPanel.Seg.mk) ((#[v.l,v.u,v.prior,v.fromLeft,v.fromRight,v.length].map mkRawNatLit).push c)

elab "orbitTables%" : term =>
  pure (mkApp2 (mkConst `OrbitPanel.Tables.mk) (Emit.numbers orders)
    (Emit.lookup (mkConst `OrbitPanel.Seg) (segments.map quoteSeg)))

def tables : Tables := orbitTables%

def tableTest : Bool := tables.test orders segments

open TrackGrams.Accessibility in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let mut done : NameMap Name := {}
  for ci in env.constants do
    if (`TrackGrams.Accessible).isPrefixOf ci.1 then
      done := done.insert (ci.1.replacePrefix `TrackGrams.Accessible .anonymous) ci.1
  let (m,s) ← (TrackGrams.Accessibility.visit `OrbitPanel.tableTest).run {env,done}
  for d in s.generated do addDecl d
  if m == `OrbitPanel.tableTest then
    addDecl (.thmDecl {name:=`OrbitPanel.table_pass, levelParams:=[],
                       type:=TrackGrams.Accessibility.yes (mkConst m), value:=reflTrue})
  else
    prove `OrbitPanel.tableTest `OrbitPanel.table_pass

theorem tables_exact : tables.Exact := Tables.checked table_pass

#print axioms tables_exact

end OrbitPanel

