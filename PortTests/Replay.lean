module
public import PortTests.Decision
import all PortTests.Decision
public import Isolate
public meta import Isolate
@[expose] public section

namespace PortTests

run_cmd Lean.Elab.Command.liftCoreM do
  Isolate.isolate `PortTests.conjunction `PortTests.Claims `PortTests.nativeProof
    `PortTests.conditional `PortTests.bits `PortTests.correct

theorem replay : 3 + 4 = seven ∧ True :=
  conditional (correct.mp (by rfl))

run_cmd Lean.Elab.Command.liftCoreM do
  let deps ← Lean.collectAxioms `PortTests.replay
  for a in deps do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected dependency {a}"

#print axioms replay
end PortTests
