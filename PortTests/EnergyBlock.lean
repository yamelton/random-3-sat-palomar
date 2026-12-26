module
public import TrackMidpoint.EnergyBuild
import all TrackMidpoint.EnergyBuild
public meta import TrackMidpoint.EnergyBuild
@[expose] public section

namespace PortTests.EnergyBlock
open Lean TrackMidpoint TrackMidpoint.Build TrackMidpoint.Energy.Generate
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def installBlock (rear : Bool) (idx : Nat) (name : Name) : CoreM Unit := do
  let k := cut rear
  let s ← prepare name rear k idx 1
  let both := bool rear
  let n := nat (count rear)
  let c := mkConst (blockCode rear idx)
  let z := mkConst ``Fast.zero
  let xs := mkConst (compactBlock rear idx)
  let old := mkApp2 (mkConst ``Fast.join)
    (mkApp3 (mkConst ``Fast.execute) both n c) z
  let h := mkApp9 (mkConst ``Fast.step) both n xs (lnil packedRowsTy) c z
    (mkConst (blockCodeProof rear idx)) (refl nTy (nat 0))
    (mkApp2 (mkConst ``Fast.start) both n)
  install name rear k s old h

end PortTests.EnergyBlock
