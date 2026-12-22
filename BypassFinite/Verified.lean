module
public import BypassFinite.Grid
import all BypassFinite.Grid
@[expose] public section


/-! Each finite grid certifies the scalar upper bounds at every
posterior. The calibration argument then supplies both height bounds. -/
namespace BypassFinite

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem grid0 : Grid.all pNum0 438 1600 78 = true := by decide +kernel
theorem grid1 : Grid.all pNum1 512 1600 46 = true := by decide +kernel

theorem reach0 : plan0.Reach fee0 := by
  refine reach rfl rfl ?_ ?_ ?_ ?_ (Grid.sound 121 grid0) <;> norm_num [fee0]

theorem reach1 : plan1.Reach fee1 := by
  refine reach rfl rfl ?_ ?_ ?_ ?_ (Grid.sound 837 grid1) <;> norm_num [fee1]

#print axioms grid0
#print axioms grid1
#print axioms reach0
#print axioms reach1
end BypassFinite
