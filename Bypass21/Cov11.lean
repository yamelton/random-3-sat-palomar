module
public import TrackBatch.SlicesA11
import all TrackBatch.SlicesA11
public meta import TrackBatch.SlicesA11
public import Bypass21.ProductsB11
import all Bypass21.ProductsB11
public meta import Bypass21.ProductsB11
public import Bypass21.ContractionGen
import all Bypass21.ContractionGen
public meta import Bypass21.ContractionGen
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Contraction.Generation.generate true true

namespace Bypass21
open TrackBatch

theorem cov11 : Contraction.Signed true true Contraction.table11 :=
  Contraction.signed (Rows.matches_of_segment Rows.matrix.ok)
    (A:=Slices.familyA11) (B:=Slices.familyB11) (V:=Product.familyB11)
    Slices.familyA11.ok Slices.familyB11.ok Product.familyB11.ok Contraction.table11.ok

#print axioms cov11
end Bypass21
