module
public import TrackOrbitPanel.Emit
import all TrackOrbitPanel.Emit
public meta import TrackOrbitPanel.Emit
public import TrackOrbitPanel.ExpPack
import all TrackOrbitPanel.ExpPack
public meta import TrackOrbitPanel.ExpPack
@[expose] public section


/-! Compact exact exponential tables. The bytes are just witnesses and
`digits_exact` is proved by kernel evaluation of the finite checker. -/
namespace OrbitPanel
open Lean SPA SPA.Global
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private meta def packed (field : Grid → ℤ) (row : Array Grid) :=
  row.foldr (fun g acc => Nat.add (field g).toNat (Nat.shiftLeft acc 64)) 0

elab "orbitExpDigits%" : term =>
  pure (mkApp2 (mkConst `OrbitPanel.Digits.mk)
    (Emit.numbers (expTables.map (packed Grid.lo)))
    (Emit.numbers (expTables.map (packed Grid.hi))))

def digits : Digits := orbitExpDigits%
def packedTest := digits.check

run_cmd Lean.Elab.Command.liftCoreM <| Emit.checked `OrbitPanel.digits_pass (mkConst `OrbitPanel.packedTest)
theorem digits_exact : digits.Exact := Digits.checked digits_pass
#print axioms digits_exact

end OrbitPanel
