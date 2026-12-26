module
public import TrackMidpoint.GramGenerate
import all TrackMidpoint.GramGenerate
public meta import TrackMidpoint.GramGenerate
@[expose] public section

/-! A small positive definite matrix with a partial final proof block.
Its rows are just large enough to cross the 8192-bit word boundary. -/
namespace PortTests.Gram
open Lean TrackBatch TrackBatch.Index.Build TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  let n := 129
  let row := `PortTests.Gram.rows
  let ty := mkConst ``Nat
  let mut data := #[]
  let mut words := #[]
  for i in [:n] do
    let mut z := 0
    for j in [:n] do
      let x := 2^63 + (i+1)*(j+1) + (if i == j then 2^50 else 0)
      z := z + (x <<< (64*j))
    let label := Name.num row i
    define label ty (Build.tagged i z)
    unless (← Build.untag (← readDefinition label)) == z do throwError "bad matrix row {i}"
    data := data.push (mkConst label)
    words := words.push z
  define row (natTo ty) (← TrackBatch.Gram.Generation.balance ty data 0 n)
  GramPrefix.Generation.certify `PortTests.Gram.test row n (2^45) (2^32) words

#print axioms test.valid
end PortTests.Gram
