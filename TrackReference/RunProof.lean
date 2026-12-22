module
public import TrackReference.RunNumbers
import all TrackReference.RunNumbers
@[expose] public section


namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem passed102 : decide (verifyRun plan 62 fine coarse = true) = true := by
  apply decide_eq_true
  rw [plan,method,transfer_eq]
  exact Grid.both Input.table History.result fine coarse _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    History.done (by decide +kernel)
    Run.acc Run.fine Run.coarse (by decide +kernel) (by decide +kernel)

#print axioms TrackReference.passed102
end TrackReference
