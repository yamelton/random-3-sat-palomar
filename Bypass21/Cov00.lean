module
public import TrackBatch.SlicesA00
import all TrackBatch.SlicesA00
public meta import TrackBatch.SlicesA00
public import Bypass21.ProductsB00
import all Bypass21.ProductsB00
public meta import Bypass21.ProductsB00
public import Bypass21.ContractionGen
import all Bypass21.ContractionGen
public meta import Bypass21.ContractionGen
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Contraction.Generation.generate false false

namespace Bypass21
open TrackBatch

theorem cov00 : Contraction.Signed false false Contraction.table00 :=
  Contraction.signed (Rows.matches_of_segment Rows.matrix.ok)
    (A:=Slices.familyA00) (B:=Slices.familyB00) (V:=Product.familyB00)
    Slices.familyA00.ok Slices.familyB00.ok Product.familyB00.ok Contraction.table00.ok

#print axioms cov00
end Bypass21
