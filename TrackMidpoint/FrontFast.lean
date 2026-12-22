module
public import TrackMidpoint.FrontPacked
import all TrackMidpoint.FrontPacked
public meta import TrackMidpoint.FrontPacked
public import TrackMidpoint.FastBuild
import all TrackMidpoint.FastBuild
public meta import TrackMidpoint.FastBuild
@[expose] public section


namespace TrackMidpoint
open TrackBatch Charge Fast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM <| Build.emitAll false

theorem front_cost (y : Radix.Data) (h u v : Nat → Nat) (B : Nat) :
    bound false (estimate 166 y h u v B) frontPacked = frontCost y h u v B := by
  rw [← front_program]
  rfl

#print axioms front_cost
end TrackMidpoint
