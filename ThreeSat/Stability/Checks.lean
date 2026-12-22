module
public import ThreeSat.Stability.Tables
public meta import ThreeSat.Stability.Tables
@[expose] public section


/-! The two finite certificate executions. The checker uses signed integers only. -/

namespace ThreeSat.Stability.Check

def testI (j : ℕ) := check iCoef j rowsI[j]!
def testJ (j : ℕ) := check jCoef j rowsJ[j]!

private theorem checkedI : (List.range 50).all testI = true := by native_decide
private theorem checkedJ : (List.range 8).all testJ = true := by native_decide

theorem okI {j : ℕ} (hj : j < 50) : check iCoef j rowsI[j]! = true :=
  List.all_eq_true.mp checkedI j (List.mem_range.mpr hj)

theorem okJ {j : ℕ} (hj : j < 8) : check jCoef j rowsJ[j]! = true :=
  List.all_eq_true.mp checkedJ j (List.mem_range.mpr hj)

end ThreeSat.Stability.Check
