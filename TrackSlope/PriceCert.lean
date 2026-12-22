module
public import TrackSlope.PriceData
import all TrackSlope.PriceData
public meta import TrackSlope.PriceData
@[expose] public section


namespace TrackSlope.Price
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  let w := mkConst ``words
  let e := mkConst ``heights
  TrackTint.Build.prove `TrackSlope.Price.sizes (mkApp (mkConst ``sizeTest) w) 41 16
  TrackTint.Build.matrix `TrackSlope.Price.entries (mkApp2 (mkConst ``test) e w) 41 8192 128

theorem correct (key : ℕ) : eval heights words key = quick := eval_eq entries sizes key

#print axioms correct
end TrackSlope.Price
