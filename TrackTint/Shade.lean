module
public import TrackMidpoint.Packed
import all TrackMidpoint.Packed
public meta import TrackMidpoint.Packed
public import TrackTint.Blocks
import all TrackTint.Blocks
public meta import TrackTint.Blocks
public import SatShade
import all SatShade
public meta import SatShade
@[expose] public section


/-! The 48-bit packed rows of the published trial. Both the decoding
and the upper bound on the resulting signed digits are kernel proofs. -/
noncomputable section
namespace TrackTint
open ThreeSat TrackMidpoint

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM Packed.tint

-- The table is a generated kernel declaration without an executable body.
noncomputable def word (j : Nat) := (tintRows[j]?).getD 0
def digit (j k : Nat) := Packed.piece (word j) k

theorem raw_eq {j k : Nat} (hj : j < 81) (hk : k < 729) :
    Linear.val (Radar.get Tint.shade j) k = (digit j k : Int)-Tint.cent := by
  have hh : j < tintRows.length := hj
  rw [tint_eq,Packed.lookup Packed.tintValue 729 tintRows j k hh hk,digit,
    word,List.getElem?_eq_getElem hh]
  rfl

def boundCell (j k : Nat) := Nat.ble (digit j k) 2000000000000
def boundRow (j : Nat) := run (boundCell j) 0 729

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackTint.Build.prove `TrackTint.bound_cert (Lean.mkConst ``boundRow) 81 1

theorem digit_bound {j k : Nat} (hj : j < 81) (hk : k < 729) : digit j k ≤ 2000000000000 := by
  have h := append (boundCell j) 0 729 (init _) (bound_cert j hj) k hk
  exact Nat.ble_eq.mp h

#print axioms raw_eq
#print axioms digit_bound

end TrackTint
