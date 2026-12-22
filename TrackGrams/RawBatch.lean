module
public import TrackGrams.RawDamp
import all TrackGrams.RawDamp
@[expose] public section


namespace TrackGrams

def testAll (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i b => cond b (f i) false) n

def candidate (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun i v =>
    Nat.add v (Nat.shiftLeft (f i) (Nat.mul 640 i))) n

def blockOK (n : Nat) (f : Nat → Nat) (z : Nat) :=
  testAll n (fun i => Nat.beq (f i) (digit z i))

def slice (data : Nat → RawNode) (r : Frame) (i : Nat) :=
  rawGap r (data i)

def sliceDamp (data : Nat → RawNode) (r : Frame) (i : Nat) :=
  rawDamp r (slice data r i)

def blockDamping (data : Nat → RawNode) (r : Frame) (b n : Nat) (z : Nat) :=
  blockOK n (fun i => sliceDamp data r (Nat.add b i)) z

end TrackGrams
