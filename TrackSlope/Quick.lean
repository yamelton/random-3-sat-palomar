module
public import TrackSlope.QuickProgram
import all TrackSlope.QuickProgram
public meta import TrackSlope.QuickProgram
@[expose] public section


namespace TrackSlope
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  Raw.quickProgram `TrackSlope.quickKernel

noncomputable def quick := quickKernel

theorem quick.correct : quick = evalQuick exp gamma := by
  rw [quick,quickKernel.correct,quickExp_eq]

#print axioms quick.correct
end TrackSlope
