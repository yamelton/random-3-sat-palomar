module
public import TrackBatch.SlicesA01
import all TrackBatch.SlicesA01
public meta import TrackBatch.SlicesA01
public import Bypass21.ProductsB01
import all Bypass21.ProductsB01
public meta import Bypass21.ProductsB01
public import Bypass21.ContractionGen
import all Bypass21.ContractionGen
public meta import Bypass21.ContractionGen
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Contraction.Generation.generate false true

namespace Bypass21
open TrackBatch

theorem cov01 : Contraction.Signed false true Contraction.table01 :=
  Contraction.signed (Rows.matches_of_segment Rows.matrix.ok)
    (A:=Slices.familyA01) (B:=Slices.familyB01) (V:=Product.familyB01)
    Slices.familyA01.ok Slices.familyB01.ok Product.familyB01.ok Contraction.table01.ok

#print axioms cov01
end Bypass21
