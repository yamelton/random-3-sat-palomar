module
public import TrackReference.Packet
import all TrackReference.Packet
public meta import TrackReference.Packet
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
@[expose] public section


theorem TrackReference.transfer_eq :
    ThreeSat.Reference.transfers = TrackReference.Scan.matrix TrackReference.Input.table :=
  rfl
#print axioms TrackReference.transfer_eq
