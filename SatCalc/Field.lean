module
public import Std
@[expose] public section


/-! Integer linear algebra and transport. Keeping the computational
definitions in a precompiled Lean library makes the 62-step check
practical. Their specifications are proved in ThreeSat.Propagation. -/

namespace ThreeSat.Propagation

@[inline] def magnitude (x : Int) := max x (-x)

abbrev Vec := Array Int

def build (n : Nat) (f : Nat → Int) : Vec := Array.ofFn (fun i : Fin n => f i)
@[inline] def read (a : Vec) (i : Nat) := a[i]?.getD 0
def collect (f : Nat → Int) : Nat → Int → Int
  | 0,a => a
  | n+1,a => collect f n (a+f n)
def total (n : Nat) (f : Nat → Int) := collect f n 0

structure Grid where
  size : Nat
  site : Nat → Int
  den : Int

namespace Grid
variable (G : Grid)

def add (v w : Vec) := build G.size fun i => read v i + read w i

end Grid

structure Plan where
  grid : Grid
  scale : Int
  numerator : Int
  denominator : Int
  coeff : Nat → Nat → Int
  miss : Nat → Int

namespace Plan
variable (A : Plan)

def multiple (n : Nat) := A.scale * A.denominator * (n+1:Int)
def product (v : Vec) (j : Nat) :=
  total A.grid.size fun i => A.coeff i j * read v i
def next (v : Vec) (n : Nat) :=
  build A.grid.size fun j => (A.product v j * A.numerator)/(A.multiple n)
def residual (v : Vec) :=
  total A.grid.size fun i => magnitude (read v i) * A.miss i

end Plan

def roundUp (x y : Int) := x/y+1

namespace Plan
def increase (A : Plan) (n : Nat) (v : Vec) (e : Int) :=
  roundUp (7 * (e + roundUp (A.residual v) A.scale)) (n+1) + A.grid.size

end Plan

structure State where
  current : Vec
  error : Int
  acc : Vec
  budget : Int
  deriving Inhabited

namespace Plan

def run (A : Plan) : Nat → State
  | 0 => ⟨#[A.scale],0,#[],0⟩
  | n+1 =>
    let s := A.run n
    ⟨A.next s.current n, A.increase n s.current s.error,
      A.grid.add s.acc s.current,s.budget+s.error⟩

end Plan

structure Scheme where
  grid : Grid
  width : Nat
  scale : Int
  numerator : Int
  denominator : Int
  loss : Int
  rows : Array Vec

namespace Scheme
variable (S : Scheme)

def vec (i : Nat) : Vec := S.rows[i]?.getD #[]
def offset (i : Nat) := i-i%S.width
def entry (i j : Nat) :=
  if j < S.offset i then 0 else read (S.vec (i%S.width)) (j-S.offset i)
def omitCost (i : Nat) :=
  let v := S.vec (i%S.width)
  let k := S.grid.size-S.offset i
  total (S.offset i) fun j => magnitude (read v (k+j))
def debts := build S.grid.size fun i => S.loss+S.omitCost i
def plan : Plan :=
  let d := S.debts
  ⟨S.grid,S.scale,S.numerator,S.denominator,S.entry,read d⟩

end Scheme

end ThreeSat.Propagation
