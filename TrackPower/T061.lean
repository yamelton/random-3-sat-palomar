module
public import TrackPower.Blocks
import all TrackPower.Blocks
public import TrackPower.T071
import all TrackPower.T071
@[expose] public section

namespace TrackPower.Right

theorem ok : Make.targetRight :=
  Make.finishRight lo mid hi

#print axioms ok

end TrackPower.Right
