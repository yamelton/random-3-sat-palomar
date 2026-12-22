module
public import PanelChecks
import all PanelChecks
public import EndpointAudit.ThreeKernel
import all EndpointAudit.ThreeKernel
@[expose] public section


namespace SPA.Global

open ThreeBox

structure Domain where
  k : Nat
  index : Nat
  left : I
  right : I
  box : Box
  inner : Box
  entry : Nat
  deriving Inhabited

def orders := PanelChecks.orders
def segments := interpolationTo orders 256
def inverseCap (k : Nat) := if k=3 then rat 14 3 else whole 5

def panelFamily (k : Nat) : Option (Array Domain) := do
  let data ← (PanelChecks.loadPanels k).toOption
  let (start,width,den,count) := if k=3 then (2100,1,500,40) else (145440,2001,16000,16)
  guard (data.denominator=10^9 && data.orders=orders && orders.size=64 &&
         orders[0]! = 1 && orders.back! = 256 && data.panels.size=count)
  let mut family := #[]
  for i in [:count] do
    let p := data.panels[i]!
    let a := start+width*i
    let b := a+width
    guard (p.k=k && p.lower.size=64 && p.upper.size=64 && 2*p.upper[0]!≤data.denominator &&
      PanelChecks.sameFraction (PanelChecks.fraction p.left) a den &&
      PanelChecks.sameFraction (PanelChecks.fraction p.right) b den)
    let mut box := #[]
    let mut inner := #[]
    for j in [:64] do
      guard (p.lower[j]! < p.upper[j]! && p.upper[j]! < data.denominator)
      let lo := rat p.lower[j]! data.denominator
      let hi := rat p.upper[j]! data.denominator
      box := box.push ⟨lo.lo,hi.hi⟩
      inner := inner.push ⟨lo.hi,hi.lo⟩
    let floor := if k=3 then rat 2 5 else rat 9 20
    guard (below floor (lowerPt box[0]!) && 0<p.entry && p.entry≤(if k=3 then 49 else 31))
    family := family.push ⟨k,i+1,rat a den,rat b den,box,inner,p.entry⟩
  return family

def panelConstants : Bool :=
  (segments.size=256 && orders.size=64) &&
  below (rat 909 100) (sub (scale ln2 16) (whole 2)) &&
  below (scale ln2 16) (rat 11091 1000) &&
  atMost (whole 2) (inverseCap 3) && atMost (whole 2) (inverseCap 4)

end SPA.Global
