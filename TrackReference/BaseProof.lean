module
public import TrackReference.BaseNumbers
import all TrackReference.BaseNumbers
@[expose] public section

namespace TrackReference
open ThreeSat ThreeSat.Reference
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem passed105 : decide (checkBase atoms nodes transfers = true) = true := by
  apply decide_eq_true
  rw [transfer_eq]
  exact Grid.checked Input.table BaseNumbers.done

#print axioms TrackReference.passed105
end TrackReference
