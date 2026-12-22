module
public import SPAnalysis.SmallPanelData
import all SPAnalysis.SmallPanelData
public import EndpointAudit.MomentQuadrature
import all EndpointAudit.MomentQuadrature
public import EndpointAudit.RoundedBinomial
import all EndpointAudit.RoundedBinomial
@[expose] public section


namespace SPA.ThreeLeft
open SiteQuadrature ThreeBox
def R := 8192
def G : Int := 2^320
def tolerance : Nat := 10^14
def bound (n j : Nat) : Int := 2^((n+1)/2+(23*j+159)/160)

def shortTail (n j h : Nat) (wt : I) : Bool :=
  if 64*n*n+j*j>256*(n+2)*h then false else
    let a := RoundedBinomial.value n j h
    wt.hi*R*(a.1.natAbs+a.2.natAbs+(2*R:Int)*2^160)*tolerance≤unit*G

def horizon (n j : Nat) (wt : I) : Nat :=
  if wt.hi*R*bound n j*tolerance≤unit then 0 else
  if shortTail n j 128 wt then 128 else
  if shortTail n j 512 wt then 512 else
  if shortTail n j 2048 wt then 2048 else R

/-- A contribution in units of 2^(-384-320). All additions before
normalization are exact integer additions, including the sign choice. -/
def addRaw (a w : I) (z : Int) : I :=
  if z<0 then ⟨a.lo+z*w.hi,a.hi+z*w.lo⟩ else ⟨a.lo+z*w.lo,a.hi+z*w.hi⟩

def addColumn (n j L : Nat) (wt : I) (s : Array I) : Array I :=
  let step (i : Nat) (v : (Int × Int) × Array I) :=
    let b := RoundedBinomial.step n j (i+1) v.1.1 v.1.2
    (b,v.2.modify i fun a => addRaw a wt (b.1*(i+1:Nat)))
  (forIn (m:=Id) [:L] ((G,0),s) fun i v => .yield (step i v)).2

def nodeWeight (ps : Array I) (n j : Nat) :=
  overNat (mul (weight n j) ps[j]!) (if j=0 then 64 else 32)

def weights (rate : I) (ms : Array Mark) (n : Nat) :=
  let ps := (columns ms n).map (damp rate)
  (ps,Array.ofFn (fun j : Fin 1025 => nodeWeight ps n j.val))

def modeAccum (n : Nat) (ws : Array I) (s : Array I) : Array I :=
  forIn (m:=Id) [:1025] s fun j a =>
    let w := ws[j]!
    .yield (addColumn n j (horizon n j w) w a)

def harmonicArray (N : Nat) : Array I :=
  forIn (m:=Id) [:N] #[zero] fun (i : Nat) a => .yield (a.push (add a.back! (rat 1 ((i+1:Nat):Int))))

def panel := (Global.groupBox 3 33).getD default
def ceiling (j : Nat) := if j<Global.headSize then upperPt panel.upper[j]! else rat 11 (6*(j+1))

def reconstructed (s : Array I) (harm : Array I) (last : I) (j : Nat) :=
  let a := s[j]!
  let val := add (rat 1 2) ⟨a.lo/G,ceilDiv a.hi G⟩
  let center := sub val (overNat (divPos harm[j]! pi) 32)
  let err := add (overNat (scale last 4) (2^16)) (add (rat 1 (10^10)) (rat (33*1025) tolerance))
  cap (add center (MomentQuadrature.symmetric err)) 0 unit

def data :=
  let rate := overNat (scale row3.left 3) 2
  let xs := products (atoms row3) 2
  let ms := makeMarks xs
  Array.ofFn (fun n : Fin 33 => weights rate ms n.val)

def images (table : Array (Array I × Array I)) :=
  let raw := forIn (m:=Id) [:33] (Array.replicate R zero) fun n a => .yield (modeAccum n table[n]!.2 a)
  let harm := harmonicArray R
  let last := table[32]!.1[0]!
  Array.ofFn (fun j : Fin R => reconstructed raw harm last j.val)

def residual (y : Array I) :=
  let law := atoms row3
  let h := sum R fun j =>
    let d := sub y[j]! (moment law (j+1))
    overNat (mul (ceiling j) (mul d d)) (j+1)
  let v := maxI y[R-1]! (moment law (R+1))
  add h (mul (rat 11 (6*R)) (mul v v))

def passed : Bool :=
  let tab := data
  let last := tab[32]!.1[0]!
  let site := retained row3 row3.left 32
  let e := add (overNat last (33*2^32)) (rat 1 (10^18))
  let gain := divPos (mul (scale row3.left 3) (residual (images tab))) (rat 2 100)
  (tab.all fun p => p.1.all ok && p.2.all (fun w => ok w && 0≤w.lo && w.hi≤6*unit)) &&
    site.2 && atMost (fieldCap (products (atoms row3) 2) (overNat (scale row3.left 3) 2)) (rat 8 5) &&
    below (add (add site.1 e) gain) zero

end SPA.ThreeLeft
