module
public import TrackOrbitPanel.MapFront
import all TrackOrbitPanel.MapFront
public meta import TrackOrbitPanel.MapFront
public import TrackOrbitPanel.MapBack
import all TrackOrbitPanel.MapBack
public meta import TrackOrbitPanel.MapBack
public import TrackOrbitPanel.MapProd0
import all TrackOrbitPanel.MapProd0
public meta import TrackOrbitPanel.MapProd0
public import TrackOrbitPanel.MapProd1
import all TrackOrbitPanel.MapProd1
public meta import TrackOrbitPanel.MapProd1
public import TrackOrbitPanel.MapProd2
import all TrackOrbitPanel.MapProd2
public meta import TrackOrbitPanel.MapProd2
public import TrackOrbitPanel.MapProd3
import all TrackOrbitPanel.MapProd3
public meta import TrackOrbitPanel.MapProd3
public import TrackOrbitPanel.MapProd4
import all TrackOrbitPanel.MapProd4
public meta import TrackOrbitPanel.MapProd4
public import TrackOrbitPanel.HighData
import all TrackOrbitPanel.HighData
public meta import TrackOrbitPanel.HighData
public import TrackGrams.CheckData
import all TrackGrams.CheckData
public meta import TrackGrams.CheckData
@[expose] public section


namespace OrbitPanel
open Lean SPA SPA.Global
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| ProjectionKind.last.complete `OrbitPanel.lowData

noncomputable def six : Six :=
  ⟨ProjectA.table,ProjectB.table,ProjectC.table,ProjectW.table,ProjectX.table,ProjectJ.table⟩

theorem six_valid : six.Valid lowData :=
  ⟨ProjectA.valid,ProjectB.valid,ProjectC.valid,ProjectW.valid,ProjectX.valid,ProjectJ.valid⟩

noncomputable def matrices : Matrices := catalogue basis lowData highData six

theorem matrices_exact : orbitMatrices=some matrices.read :=
  catalogue_eq basis_exact TrackGrams.data (low_ok basis_exact TrackGrams.data lowValid)
    highValid six_valid

#print axioms matrices_exact

def matricesRead : CoreM Matrices := do
  let d ← readLow
  let high ← Rows.readAll `OrbitPanel.HighRows 1216 readR
  let b : Basis := ⟨scalars,tables,fun _ => default,fun _ _ => TrackGrams.packedStart⟩
  return catalogue b d (fun i => high[i]!) (← sixRead)

end OrbitPanel
