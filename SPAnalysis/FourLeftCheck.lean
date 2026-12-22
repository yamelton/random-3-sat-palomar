module
public import CertifiedDecision
public import SPAnalysis.SmallPanelData
import all SPAnalysis.SmallPanelData
public meta import SPAnalysis.SmallPanelData
public import EndpointAudit.MomentQuadrature
import all EndpointAudit.MomentQuadrature
public meta import EndpointAudit.MomentQuadrature
@[expose] public section


namespace SPA.MomentQuadrature
open SiteQuadrature

def fourBounds := (Global.groupBox 4 6).getD default
def fourResidual (y : Array I) : I :=
  let R := Global.headSize
  let xs := atoms row4
  let head := sum R fun j =>
    let delta := sub y[j]! (moment xs (j+1))
    overNat (mul (powI (ThreeBox.upperPt fourBounds.upper[j]!) 2) (mul delta delta)) (j+1)
  let v := maxI (cap y[R-1]! 0 unit) (moment xs (R+1))
  let tail := overNat (mul (mul v v) (powI (rat 2 R) 2)) 2
  add head tail

def fourLeftTest : Bool :=
  let r := row4
  let R := Global.headSize
  let t := r.left
  let rate := overNat (scale t 4) 2
  let xs := products (atoms r) 3
  let ms := makeMarks xs
  let rows := Array.ofFn fun n : Fin 25 => momentRow ms rate n.val R
  let y := updated rows R
  let s := retained r t 24
  let se := add (overNat rows[24]!.atZero ((2^24)*25)) (rat 1 (10^18))
  let q := qBound 4
  let gain := divPos (mul (scale t 6) (fourResidual y)) (sub one q)
  rows.all (·.valid) && 0≤(radius rows).lo && s.2 && atMost (fieldCap xs rate) (rat 8 5) &&
    below q one && below (add (add s.1 se) gain) zero

theorem four_left_test : fourLeftTest=true := by record_decision

end SPA.MomentQuadrature
