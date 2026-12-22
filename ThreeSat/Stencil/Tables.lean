module
public import Std
@[expose] public section


/-! Integer coefficients for interpolation about the middle two nodes. -/
namespace ThreeSat.Stencil

def size : Nat := 64
def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1)*fac n
def common : Int := 2^63 * fac 63

def multiply (a : Array Int) (z : Int) : Array Int :=
  Array.ofFn fun i : Fin (a.size+1) =>
    (if i.val = 0 then 0 else a.getD (i.val-1) 0) - z*a.getD i.val 0

def make (i : Nat) :=
  let v := fac 63 / (fac i * fac (63-i))
  (List.range size).foldl
    (fun a j => if i = j then a else multiply a (2*j-63))
    #[if i%2 = 1 then v else -v]

def table := (Array.range size).map make

end ThreeSat.Stencil
