module
public import TrackTint.CapData
import all TrackTint.CapData
public meta import TrackTint.CapData
public import TrackTint.RealCert
import all TrackTint.RealCert
public meta import TrackTint.RealCert
public import TrackTint.Imag20Cert
import all TrackTint.Imag20Cert
public meta import TrackTint.Imag20Cert
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackTint
open ThreeSat Lean

run_cmd Lean.Elab.Command.liftCoreM do
  Build.matrix `TrackTint.capsChecked (mkApp4 (mkConst ``capTest)
    (mkConst ``realAt) (mkConst ``imag20At) (mkConst ``t20) (mkConst ``capTable)) 8 161 8
  Build.prove `TrackTint.tailChecked (mkApp4 (mkConst ``capTail)
    (mkConst ``realAt) (mkConst ``imag20At) (mkConst ``t20) (mkConst ``capTable)) 33 8

theorem cap_eq (j k : ℕ) :
    Discount.read (Discount.caps (Reference.marks Reference.atoms)) j k = (TrackTint.cap j k:ℤ) :=
  caps_exact real_ok imag20_ok cert20 capsChecked tailChecked j k

#print axioms cap_eq

end TrackTint
