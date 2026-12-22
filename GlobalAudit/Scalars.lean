module
public import EndpointAudit.ThreeKernel
import all EndpointAudit.ThreeKernel
@[expose] public section


namespace SPA.Global
open ThreeBox

def posExp (x : I) := recipPos (expNeg (neg x))
def prob (k : Nat) := rat 1 (2^k)
def epsilon (k : Nat) := mul (rat (121*k) 100) (prob k)
def lowMean (k : Nat) := overNat (sub one (prob k)) 2

/-- Moment cap from the common profile and the inverse-moment inequality. -/
def commonCap (k h : Nat) : I :=
  if h=0 then one else
  minI (add (overNat (epsilon k) 2) (overNat (sub one (epsilon k)) (2^h)))
       (rat (7*(h-1)^(h-1)) (4*h^h))

def commonInvariance (k : Nat) : Bool := Id.run do
  let m := k-1
  let C := rat 7 8
  let mu := lowMean k
  let hi := overNat (scale ln2 (k*2^k)) 2
  let lo := sub hi (whole k)
  let mut J := zero
  let mut B := zero
  let mut harmonic := zero
  for h in [1:129] do
    if h≥2 then
      let power := powI (commonCap k h) m
      J := add J power
      B := add B (overNat (scale (mul harmonic power) 2) h)
    harmonic := add harmonic (rat 1 h)
  J := add J (overNat (powI C m) ((m-1)*128^(m-1)))
  B := add B (scale (mul (powI (overNat C 128) m) (add (overNat harmonic m) (rat 1 (m-1)))) 2)
  let z := expNeg (neg (mul lo (powI mu m)))
  let z1 := mul z (expNeg (neg (overNat (mul lo (powI mu (2*m))) 4)))
  let bump := posExp (mul hi (powI (commonCap k 2) m))
  let mean := sub (sub (rat 1 2) (overNat z1 4))
                  (overNat (add (powI z 2) (mul (powI z 3) bump)) 8)
  let v := mul hi B
  let av := mul (rat 4 5) v
  let denom := add one (scale av 2)
  let gaussian := divPos (scale (sqrtI denom) 2)
                         (mul (add one av) (add one (posExp (divPos v denom))))
  let inv := sub (add one (posExp (mul hi J))) (expNeg (neg (overNat hi (2^m))))
  return below mu mean && below (sub one (epsilon k)) gaussian &&
    below inv (rat 11 4) && below z (scale (prob k) 2)

/-- Base values of the decreasing majorants in the common-class proof. -/
def uniformInvariance : Bool := Id.run do
  let k := 8
  let p := prob k
  let eps := epsilon k
  let a := rat 17 10
  let c := rat 7 8
  let loss := mul (scale p k) (add (whole 2) (scale ln2 (k-1)))
  let growth := posExp (scale (mul (mul a ln2) (scale p k)) 2)
  let j := add (posExp (rat 265 1000))
    (scale (mul (mul (powI c 2) (powI (rat 56 100) 5)) (sub (overNat (powI pi 2) 6) (rat 5 4))) 16)
  let meanCost := add (overNat a 4) (overNat (add (mul (powI a 2) p) (scale (mul (powI a 3) (powI p 2)) 2)) 8)
  return below (scale eps (k-1)) (rat 265 1000) &&
    below (add (rat 1 8) (overNat (scale eps 3) 8)) (rat 14 100) &&
    below j a && below (mul a ln2) (rat 121 100) &&
    below (add one growth) (rat 11 4) && below (posExp loss) a &&
    below growth (whole 2) && below meanCost (rat 1 2)

def uniformContraction : Bool :=
  below ln2 (rat 694 1000) && below (qBound 6) (rat 797 1000) &&
  below (qBound 8) (rat 1 3) &&
  below (add (overNat (epsilon 6) 2) (overNat (sub one (epsilon 6)) 4)) (rat 28 100) &&
  below (rat (56*7) (100*5)) one &&
  below (rat 2018 100) (sub (scale ln2 32) (whole 2)) &&
  below (scale ln2 32) (rat 2219 100)

def largeKBase : Bool := Id.run do
  let k := 11
  let p := prob k
  let S := add (overNat (powI (rat 26 100) (k-2)) 2)
               (mul (rat 55 100) (powI (rat 13 100) (k-3)))
  let gain := mul (overNat (scale ln2 3) 4) (add (rat 4 9) (divPos (scale S (k*k)) (scale p 4)))
  let base := overNat (powI ln2 2) 4
  let lo := sub (sub base (overNat (sub (rat 1 8) (overNat ln2 12)) (k*k))) (scale p (2*k))
  let hi := add (add base (overNat (sub one ln2) (4*k))) (scale p (2*k))
  return below gain (rat 1 3) && below (rat 105 1000) lo && below hi (rat 14 100) &&
    below (rat 98 100) (sub one (scale p k)) &&
    below (divPos (mul (rat 7 8) (powI (rat 26 100) (k-1))) p) (rat 1 100) &&
    below (add (overNat (add one ln2) 2) (mul (rat (2*k*k) 3) p)) (whole 2)

def scalarOK : Bool :=
  #[5,6,7].all commonInvariance && uniformInvariance && uniformContraction && largeKBase

end SPA.Global
