module
public import TrackOrbitPanel.LowRows0
import all TrackOrbitPanel.LowRows0
public meta import TrackOrbitPanel.LowRows0
public import TrackOrbitPanel.LowRows1
import all TrackOrbitPanel.LowRows1
public meta import TrackOrbitPanel.LowRows1
public import TrackOrbitPanel.LowRows2
import all TrackOrbitPanel.LowRows2
public meta import TrackOrbitPanel.LowRows2
public import TrackOrbitPanel.LowRows3
import all TrackOrbitPanel.LowRows3
public meta import TrackOrbitPanel.LowRows3
public import TrackOrbitPanel.LowRows4
import all TrackOrbitPanel.LowRows4
public meta import TrackOrbitPanel.LowRows4
@[expose] public section


namespace OrbitPanel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| lowSpec.complete (fun i => 65*i) 19

noncomputable def lowData := LowRows.table

theorem lowValid : Rows.At (LowRow.test basis) 0 1235 lowData := LowRows.valid

#print axioms lowValid

end OrbitPanel
