module
public import TrackBatch.Proposed
import all TrackBatch.Proposed
public import TrackTint.TestCaps
import all TrackTint.TestCaps
@[expose] public section


namespace TrackBatch.WeightRows
open ThreeSat

theorem proposed_eq (j k : Nat) :
    Discount.read (Discount.caps (Reference.marks Reference.atoms)) j k = (proposed j k:Int) :=
  TrackTint.cap_eq j k

#print axioms TrackBatch.WeightRows.proposed_eq
end TrackBatch.WeightRows
