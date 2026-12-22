module
public import Std
@[expose] public section


/-! Fixed point balls for verified scalar real and complex expressions.
The common binary denominator is arbitrary precision. -/

namespace ThreeSat.Enclosure

def D : Int := 2^260
def mag (a : Int) := max a (-a)

structure Box where
  mid : Int
  err : Int
  deriving Inhabited, Repr

namespace Box

def int (x : Int) : Box := ⟨x*D,0⟩
instance : Zero Box := ⟨int 0⟩
instance : One Box := ⟨int 1⟩
def lo (x : Box) := x.mid-x.err
def hi (x : Box) := x.mid+x.err
def size (x : Box) := mag x.mid+x.err
def grow (x : Box) (a : Int) : Box := ⟨x.mid,x.err+a⟩
def tie (l h : Int) : Box := ⟨(l+h)/2,(h-l)/2+1⟩
def widen (x y : Box) := tie x.lo y.hi

instance : Add Box := ⟨fun x y => ⟨x.mid+y.mid,x.err+y.err⟩⟩
instance : Neg Box := ⟨fun x => ⟨-x.mid,x.err⟩⟩
instance : Sub Box := ⟨fun x y => x + -y⟩
instance : Mul Box := ⟨fun x y =>
    ⟨x.mid*y.mid/D,(mag x.mid*y.err+x.err*y.size)/D+2⟩⟩

def scale (x : Box) (a : Int) : Box := ⟨x.mid*a,x.err*mag a⟩
def div (x : Box) (d : Int) : Box := ⟨x.mid/d,x.err/d+2⟩
def rat (a b : Int) := (int a).div b
def recip (x : Box) := tie (D^2/max 1 x.hi) (D^2/max 1 x.lo+1)
def quot (x y : Box) := x * y.recip

def pow (x : Box) (m : Nat) : Box :=
  if h : m=0 then 1 else
    let a := pow x (m/2)
    if m%2=0 then a*a else a*a*x
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def series (x : Box) : Nat → Box × Box
  | 0 => (1,0)
  | j+1 =>
    let a := series x j
    ((a.1*x).div (j+1),a.2+a.1)

def square (x : Box) : Nat → Box
  | 0 => x
  | j+1 =>
    let t := square x j
    t*t

def evalExp (x : Box) :=
  let v := x.div (2^26)
  square ((series v 20).2.grow 1) 26

end Box

structure CBox where
  re : Box
  im : Box
  deriving Inhabited, Repr

namespace CBox
instance : Zero CBox := ⟨⟨0,0⟩⟩
instance : One CBox := ⟨⟨1,0⟩⟩
instance : Add CBox := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Neg CBox := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Sub CBox := ⟨fun x y => x + -y⟩
instance : Mul CBox := ⟨fun x y =>
  ⟨x.re*y.re-x.im*y.im,x.im*y.re+x.re*y.im⟩⟩
def div (x : CBox) (d : Int) : CBox := ⟨x.re.div d,x.im.div d⟩
def grow (x : CBox) (a : Int) : CBox := ⟨x.re.grow a,x.im.grow a⟩
def pow (x : CBox) (m : Nat) : CBox :=
  if h : m=0 then 1 else
    let a := pow x (m/2)
    if m%2=0 then a*a else a*a*x
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
def series (x : CBox) : Nat → CBox × CBox
  | 0 => (1,0)
  | j+1 =>
    let a := series x j
    ((a.1*x).div (j+1),a.2+a.1)
def square (x : CBox) : Nat → CBox
  | 0 => x
  | j+1 =>
    let t := square x j
    t*t
def evalExp (x : CBox) :=
  let v := x.div (2^26)
  square ((series v 20).2.grow 1) 26
end CBox

end ThreeSat.Enclosure
