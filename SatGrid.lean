module
public import SatBall
import all SatBall
@[expose] public section


/-! Evaluation of both Fourier densities and the two families of columns
on a midpoint mesh, using only integer computations. -/

namespace ThreeSat.Weights

open Enclosure

abbrev Key := Nat × Int

def piBox :=
  Box.widen (Box.rat 314159265358979323846 (10^20))
    (Box.rat 314159265358979323847 (10^20))
def freq (N : Nat) (i : Int) := Box.rat (1+2*i) (2*N)
def base (j : Nat) := Box.rat (j+1) 2

def rho (x : Box) : Nat → Box
  | 0 =>
    let z := piBox*x
    (z.evalExp + (-z).evalExp).recip
  | 1 =>
    let z := piBox*x
    x.quot (z.evalExp - (-z).evalExp)
  | j+2 =>
    let u := base j
    ((rho x j * (u*u+x*x)).div (j+1)).div (j+2)

def top (x : Box) : Nat → Box
  | 0 => ((rho x 0).scale 4).quot (1+(x*x).scale 4)
  | 1 => (rho x 1).quot (x*x)
  | j+2 => ((rho x j).div (j+1)).div (j+2)

def wt (a : Bool) (N : Nat) (p : Key) :=
  let x := Box.rat (mag (1+2*p.2)) (2*N)
  (if a then top x p.1 else rho x p.1).div N

def node (a : Bool) (N : Nat) (p : Key) : CBox :=
  ⟨if a then base p.1 else (base p.1 - 1),freq N p.2⟩

def col (z : CBox) : Nat → CBox
  | 0 => 1
  | i+1 => ((⟨Box.int i,0⟩ - z)*col z i).div (i+1)

def values (a : Bool) (N : Nat) (p : Key) (m : Nat) :=
  col (node a N p) (if a then m+2 else m)

end ThreeSat.Weights
