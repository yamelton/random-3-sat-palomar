module
public import SatRadar
import all SatRadar
@[expose] public section


/-! Certified discrete samples for the complex matrix rules. -/
namespace ThreeSat.Radar

open Linear Enclosure Packet

instance (n : Nat) : Inhabited (Split n) := ⟨⟨default,default⟩⟩
abbrev Parts (n : Nat) := Array (Split n × Split n)

def prepare (n : Nat) (A : Chart) : Parts n :=
  A.map fun p => (split n radix p.re,split n radix p.im)

def expo (a : Bool) (x : Box) :=
  let v := ((-x).div 2).evalExp
  arr 41 fun j => v.pow (if a then j+1 else j+3)

def phase (x : Box) :=
  let u := CBox.evalExp ⟨0,(-x).div 28⟩
  arr 183 fun j => u.pow (2*j+1)

def adjust (T : Array CBox) (k : Int) :=
  let y := get T ((1+2*k).natAbs / 2)
  if 0 ≤ k then y else CBox.mk y.re (-y.im)

def target (R : Array Box) (T : Array CBox) (v : Box) (p : Beam) :=
  let h := get R p.key.1
  let z := adjust T p.key.2
  CBox.mk (((h*z.re-v).scale p.wt).div W) (((h*z.im).scale p.wt).div W)

def total (n : Nat) (f : Nat → Int) :=
  (Array.range n).foldl (fun (t : Int) i => t+f i) 0

def project (a : Bool) (L : Nodes) (t : Box) :=
  let v := if a then (1:Box) else t*t
  L.map fun m => m.scale * m.power a (1-t) * v

def center (x : Box) := x.mid * unit / D
def tight (x : Box) : Bool := decide (x.err*unit ≤ D)
def vec (n : Nat) (V : Array Box) := split n radix (V.map center)
def predictor {n : Nat} (R V : Split n) : Box :=
  ⟨exactDot radix R V * 2^163,32*2^210⟩

def charge {n : Nat} (V : Split n) (p : Split n × Split n) (z : CBox) :=
  (predictor p.1 V-z.re).size^2 + (predictor p.2 V-z.im).size^2

def bill (a : Bool) (L : Nodes) (A : Chart) (C : Parts L.size) (x : Box) :=
  let u := (-x).evalExp
  let b := if a then u else (0:Box)
  let R := expo a x
  let T := phase x
  let Y := project a L u
  let V := vec L.size Y
  let sum := total A.size fun i => charge V (get C i) (target R T b (beam A i))
  (Y.all tight,sum)

def cutoff (a : Bool) : Int := if a then 60 else 3

def attempt (a : Bool) (L : Nodes) (A : Chart) (C : Parts L.size) (x : Box) :=
  let r := bill a L A C x
  r.1 && decide (r.2 * 10^22 ≤ (D * cutoff a)^2)

def run (a : Bool) (L : Nodes) (A : Chart) :=
  let C := prepare L.size A
  allX a fun b k => attempt a L A C (offset b k)

end ThreeSat.Radar
