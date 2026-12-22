module
public import SatBatch
import all SatBatch
@[expose] public section


/-! A rational test for the sufficient matrix inequality at the
uninformative endpoint. The signed products are formed before the
positive semidefinite test. -/
namespace ThreeSat.Batch

open Phase Discount Linear

def get (A : Numbers) (i j : Nat) := lookup (lookup A i) j

def addend (X Y Z T : Numbers) (i j : Nat) :=
  get X i j - get Y i j - get Z i j + get T i j

def levy (m : Nat) (u : Int) :=
  Linear.norm*(50000359*u*u)/(35900000 * 10^18 * ((m:Int)+1) * ((m:Int)+2))

def entry (m : Nat) (u v w : Int) (i j : Nat) :=
  delta (Linear.norm - levy m u) i j +
    Linear.norm*(2*u*v*w)/(S*S*10^18)

def matrix (L : Support) (a : Array Int) (X Y Z T : Numbers) (i j : Nat) :=
  entry (lookup L i).1 (lookup a i) (lookup a j) (addend X Y Z T i j) i j

def slack := Linear.norm/200
def tol := Linear.norm/1000000

def check (L : Support) (a : Array Int) (X Y Z T : Bool × Numbers) :=
  X.1 && Y.1 && Z.1 && T.1 &&
    Linear.check L.size (matrix L a X.2 Y.2 Z.2 T.2) slack tol

def verify (P : Panel) (L : Support) (a : Array Int) :=
  let W := weights (caps P)
  let A := chart true
  let B := chart false
  check L a (pass W L A B false false) (pass W L A B false true)
    (pass W L A B true false) (pass W L A B true true)

end ThreeSat.Batch
