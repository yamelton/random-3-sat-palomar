module
public import Direct.Finite
import all Direct.Finite
@[expose] public section


/-! Small regression tests of the finite arithmetic. The same input
passes at 30 and fails at 3. No compiler evaluation is used in the proofs. -/
namespace Random3SAT.RationalTest

def exampleData : Certificate :=
  ⟨⟨4,0,fun i => if i.val = 1 then 1 else 0⟩, 1, 1, 1⟩

set_option maxHeartbeats 800000 in
theorem example_passes : check 30 exampleData = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem example_fails : check 3 exampleData = false := by decide +kernel

end Random3SAT.RationalTest
