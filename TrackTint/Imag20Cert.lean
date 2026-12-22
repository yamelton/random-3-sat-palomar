module
public import TrackTint.Compiler
import all TrackTint.Compiler
public meta import TrackTint.Compiler
public import TrackTint.Inputs
import all TrackTint.Inputs
public meta import TrackTint.Inputs
public import TrackTint.Imag20Data
import all TrackTint.Imag20Data
public meta import TrackTint.Imag20Data
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option pp.maxSteps 5000

namespace TrackTint

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.specialize 20 161 8 `TrackTint.markTable `TrackTint.imag20Words `TrackTint.imag20Program
  Compiler.verify 20 161 8 `TrackTint.markTable `TrackTint.imag20Words
    `TrackTint.imag20Program `TrackTint.imag20Checked 4

theorem imag20_ok (j : ℕ) (hj : j < 161) : ImagRow 20 j (imag20At j) := by
  rw [imag20At_eq j hj]
  exact imag_row mark_ok imag20Checked imag20Fits (by decide) j hj

#print axioms imag20_ok

end TrackTint
