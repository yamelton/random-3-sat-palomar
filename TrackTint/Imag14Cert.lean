module
public import TrackTint.Compiler
import all TrackTint.Compiler
public meta import TrackTint.Compiler
public import TrackTint.Inputs
import all TrackTint.Inputs
public meta import TrackTint.Inputs
public import TrackTint.Imag14Data
import all TrackTint.Imag14Data
public meta import TrackTint.Imag14Data
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option pp.maxSteps 5000

namespace TrackTint

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.specialize 14 729 10 `TrackTint.markTable `TrackTint.imag14Words `TrackTint.imag14Program
  Compiler.verify 14 729 10 `TrackTint.markTable `TrackTint.imag14Words
    `TrackTint.imag14Program `TrackTint.imag14Checked 1

theorem imag14_ok (j : ℕ) (hj : j < 729) : ImagRow 14 j (imag14At j) := by
  rw [imag14At_eq j hj]
  exact imag_row mark_ok imag14Checked imag14Fits (by decide) j hj

#print axioms imag14_ok

end TrackTint
