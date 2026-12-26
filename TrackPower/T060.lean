module
public import TrackPower.Blocks
import all TrackPower.Blocks
public import TrackPower.T077
import all TrackPower.T077
@[expose] public section

namespace TrackPower.Left

theorem ok : Make.targetLeft :=
  Make.finishLeft lo mid hi

#print axioms ok

end TrackPower.Left
