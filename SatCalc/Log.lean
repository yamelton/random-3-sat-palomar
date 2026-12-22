module
public import Std
@[expose] public section


/-! Integer evaluation of log(2^e/x) for positive integers x no larger
than 2^e. The error proof is in ThreeSat.FixedLog. -/
namespace ThreeSat.FixedLog

def prec : Int := 10^34

def series (A B : Int) : Nat → Int × Int
  | 0 => (2*prec*A/B,0)
  | j+1 =>
    let s := series A B j
    (s.1*(A*A)/(B*B),s.2+s.1/(2*(j:Int)+1))

def halfLog (x d : Int) : Int := (series (d-x) (d+x) 34).2
def ln2 := halfLog 1 2
def shift (e : Nat) (x : Int) := e-(x.natAbs.log2+1)
def fixed (e : Nat) (x : Int) :=
  let k := shift e x
  k*ln2 + halfLog (x*2^k) (2^e)

def total (L : List (Int × Int)) (f : Int → Int) : Int :=
  L.foldl (fun s p => s+p.2*f p.1) 0

def clause (L : List (Int × Int)) :=
  total L (fun x => fixed 195 (2^195-x))

def site (L : List (Int × Int)) :=
  total L (fun x => total L (fun y => fixed 308 (2^154*(x+y)-x*y)))

end ThreeSat.FixedLog
