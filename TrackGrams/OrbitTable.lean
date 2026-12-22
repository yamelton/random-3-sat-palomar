module
public import TrackGrams.OrbitRows0
import all TrackGrams.OrbitRows0
public meta import TrackGrams.OrbitRows0
public import TrackGrams.OrbitRows1
import all TrackGrams.OrbitRows1
public meta import TrackGrams.OrbitRows1
public import TrackGrams.OrbitRows2
import all TrackGrams.OrbitRows2
public meta import TrackGrams.OrbitRows2
public import TrackGrams.OrbitRows3
import all TrackGrams.OrbitRows3
public meta import TrackGrams.OrbitRows3
public import TrackGrams.PackedProof
import all TrackGrams.PackedProof
public meta import TrackGrams.PackedProof
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| RowTable.orbit.finish 19

noncomputable def packedAt (n j : ℕ) := OrbitData.table (Nat.add (Nat.mul 513 n) j)

theorem packed_at {n j : ℕ} (hn : n < 19) (hj : j < 513) :
    packedEval 1 n j 256 = packedAt n j := by
  have H := OrbitData.valid (513*n+j) (Nat.zero_le _) (show 513*n+j<9747 by omega)
  rw [show (513*n+j)/513=n by omega,show (513*n+j)%513=j by omega] at H
  exact H

#print axioms packed_at

end TrackGrams
