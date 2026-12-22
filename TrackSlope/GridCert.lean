module
public import TrackSlope.FactorCert
import all TrackSlope.FactorCert
public meta import TrackSlope.FactorCert
public import TrackSlope.ProductProgram
import all TrackSlope.ProductProgram
public meta import TrackSlope.ProductProgram
public import TrackSlope.Tables
import all TrackSlope.Tables
public meta import TrackSlope.Tables
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
open ThreeSat Lean

run_cmd Lean.Elab.Command.liftCoreM do
  Raw.productProgram `TrackSlope.expProduct `TrackSlope.fullLarge `TrackSlope.fullSmall
    `TrackSlope.compactLarge `TrackSlope.compactSmall
  TrackTint.Build.matrix `TrackSlope.products_ok (mkConst `TrackSlope.expProduct) 833 1024 64

theorem exp_eq (i : ℕ) (hi : i ≤ 851968) : Radar.get table.exp i = (exp i).val := by
  rw [exp.correct]
  exact estimate_eq large_ok small_ok (checkTransfer expProduct.correct products_ok) i hi

#print axioms exp_eq
end TrackSlope
