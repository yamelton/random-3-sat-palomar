module
public import TrackSlope.GammaData
import all TrackSlope.GammaData
public meta import TrackSlope.GammaData
public import TrackSlope.FastExp
import all TrackSlope.FastExp
public meta import TrackSlope.FastExp
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
open ThreeSat Lean

run_cmd Lean.Elab.Command.liftCoreM do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  TrackTint.Build.prove `TrackSlope.gamma_ok (mkApp2 (mkConst ``gammaCheck)
    (mkConst ``fastGamma) (mkConst ``gamma)) 53249 32
  IO.println s!"Gamma checked in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."

theorem curve_eq (j : ℕ) (hj : j ≤ 53248) : Linear.val table.curve j = (gamma j:ℤ) :=
  curve_table fastGamma.correct gamma_ok j hj

#print axioms curve_eq
end TrackSlope
