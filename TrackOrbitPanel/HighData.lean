module
public import TrackOrbitPanel.HighRows0
import all TrackOrbitPanel.HighRows0
public meta import TrackOrbitPanel.HighRows0
public import TrackOrbitPanel.HighRows1
import all TrackOrbitPanel.HighRows1
public meta import TrackOrbitPanel.HighRows1
public import TrackOrbitPanel.HighRows2
import all TrackOrbitPanel.HighRows2
public meta import TrackOrbitPanel.HighRows2
public import TrackOrbitPanel.HighRows3
import all TrackOrbitPanel.HighRows3
public meta import TrackOrbitPanel.HighRows3
public import TrackOrbitPanel.HighRows4
import all TrackOrbitPanel.HighRows4
public meta import TrackOrbitPanel.HighRows4
@[expose] public section


namespace OrbitPanel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| highSpec.complete (fun i => 64*i) 19

noncomputable def highData := HighRows.table

theorem highValid : Rows.At (highTest basis) 0 1216 highData := HighRows.valid

#print axioms highValid

end OrbitPanel
