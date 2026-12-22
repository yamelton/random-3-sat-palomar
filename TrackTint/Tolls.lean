module
public import TrackTint.Toll
import all TrackTint.Toll
public meta import TrackTint.Toll
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  TrackTint.Build.runTolls 14 729 `TrackTint.t14 `TrackTint.cert14
  TrackTint.Build.runTolls 20 161 `TrackTint.t20 `TrackTint.cert20

namespace TrackTint
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open ThreeSat ThreeSat.Enclosure

theorem t14_eq {k : ℕ} (hk : k < 729) :
    (part t14 k : ℤ) = (Phase.toll 14 k).hi := part_eq cert14 hk
theorem t20_eq {k : ℕ} (hk : k < 161) :
    (part t20 k : ℤ) = (Phase.toll 20 k).hi := part_eq cert20 hk

def budget (t j k : ℕ) := part t k * (3 * 2^((j+1)/2))

theorem budget_eq {N t K : ℕ} (h : All (validToll N t) K) (j : ℕ)
    {k : ℕ} (hk : k < K) :
    (budget t j k : ℤ) = Phase.budget N j k := by
  simp only [budget,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,part_eq h hk,
    Phase.budget,Box.scale,Box.hi]
  rw [TrackPower.mag_abs,abs_of_nonneg (by positivity),add_mul]

#print axioms t14_eq
#print axioms t20_eq

end TrackTint
