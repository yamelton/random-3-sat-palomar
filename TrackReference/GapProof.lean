module
public import TrackReference.GapNumbers
import all TrackReference.GapNumbers
@[expose] public section

namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem passed101 : decide
    (Residual.test square (10^76) (Residual.gaps den square coarse) gapRule = true) = true :=
  Gap.expected coarse gapRule (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Gap.output Gap.control (by decide +kernel)

#print axioms TrackReference.passed101
end TrackReference
