module
public import TrackTint.Contain
import all TrackTint.Contain
public meta import TrackTint.Contain
public import TrackTint.RealCert
import all TrackTint.RealCert
public meta import TrackTint.RealCert
public import TrackTint.Imag14Cert
import all TrackTint.Imag14Cert
public meta import TrackTint.Imag14Cert
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackTint
open ThreeSat Lean

run_cmd Lean.Elab.Command.liftCoreM do
  Build.matrix `TrackTint.checked119 (mkApp2 (mkConst ``paidCell)
    (mkConst ``realAt) (mkConst ``imag14At)) 81 729 16

theorem passed119 :
    decide (Tint.paid Tint.shade (Reference.marks Reference.atoms) = true) = true :=
  sufficient realAt imag14At real_ok imag14_ok checked119

#print axioms passed119

end TrackTint
