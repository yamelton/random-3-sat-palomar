module
public import TrackOrbitPanel.Scalars
import all TrackOrbitPanel.Scalars
public meta import TrackOrbitPanel.Scalars
public import TrackOrbitPanel.Emit
import all TrackOrbitPanel.Emit
public meta import TrackOrbitPanel.Emit
@[expose] public section


namespace OrbitPanel
open SPA SPA.Global Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private meta def quoteR (x : I) := mkApp2 (mkConst `OrbitPanel.R.positive)
  (mkRawNatLit x.lo.toNat) (mkRawNatLit x.hi.toNat)

elab "orbitScalars%" : term =>
  pure (mkApp3 (mkConst `OrbitPanel.Scalars.mk) (quoteR pi)
    (quoteR TrackGrams.decayRoot) (quoteR ThreeBox.aliasFactor))

def scalars : Scalars := orbitScalars%

run_cmd Lean.Elab.Command.liftCoreM <| Emit.checked `OrbitPanel.scalars_pass (mkApp (mkConst `OrbitPanel.Scalars.test) (mkConst `OrbitPanel.scalars))

theorem scalars_exact : scalars.Exact := Scalars.checked scalars_pass

#print axioms scalars_exact

end OrbitPanel

