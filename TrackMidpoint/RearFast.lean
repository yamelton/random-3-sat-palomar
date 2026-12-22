module
public import TrackMidpoint.RearPacked
import all TrackMidpoint.RearPacked
public meta import TrackMidpoint.RearPacked
public import TrackMidpoint.FastBuild
import all TrackMidpoint.FastBuild
public meta import TrackMidpoint.FastBuild
@[expose] public section


namespace TrackMidpoint
open TrackBatch Charge Fast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM <| Build.emitAll true

theorem rear_cost (y : Radix.Data) (h u v : Nat → Nat) (B : Nat) :
    bound true (estimate 91 y h u v B) rearPacked = rearCost y h u v B := by
  rw [← rear_program]
  rfl

#print axioms rear_cost
end TrackMidpoint
