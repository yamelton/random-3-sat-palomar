module
public import TrackOrbitPanel.ColumnProof
import all TrackOrbitPanel.ColumnProof
public import TrackOrbitPanel.LowData
import all TrackOrbitPanel.LowData
@[expose] public section


namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def readLow : CoreM LowData := do
  let a ← Rows.readAll `OrbitPanel.LowRows 1235 LowRow.read
  return fun i => a[i]!

def frontMaps : CoreM Unit := do
  let d ← readLow
  for p in [ProjectionKind.first,ProjectionKind.second,ProjectionKind.third] do
    p.small `OrbitPanel.lowData d

def backMaps : CoreM Unit := do
  let d ← readLow
  for p in [ProjectionKind.fourth,ProjectionKind.fifth] do
    p.small `OrbitPanel.lowData d

def productMaps (start stop : ℕ) : CoreM Unit := do
  let d ← readLow
  ProjectionKind.last.blocks `OrbitPanel.lowData d start stop

end OrbitPanel
