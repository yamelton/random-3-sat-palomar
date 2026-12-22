module
public import TrackQuadrature.ValueTerm
import all TrackQuadrature.ValueTerm
public import TrackQuadrature.Circuit
import all TrackQuadrature.Circuit
@[expose] public section


/-! A single checked natural kernel serves every cell of all 23 bands. -/
namespace TrackWindowScore.Compiler
open Lean TrackPower TrackStability TrackQuadrature.Kernel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

structure Signed where
  p : W
  n : W

def Signed.read (e : Expr) : Signed := ⟨⟨.proj ``Z 0 e⟩,⟨.proj ``Z 1 e⟩⟩
def Signed.write (x : Signed) := mkApp2 (mkConst ``Z.mk) x.p.e x.n.e
def Signed.mag (x : Signed) := x.p-x.n+(x.n-x.p)
def Signed.minus (x : Signed) : Signed := ⟨x.n,x.p⟩
def Signed.add (x y : Signed) : Signed := ⟨x.p+y.p,x.n+y.n⟩
def Signed.mul (x y : Signed) : Signed := ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩
def Signed.smul (x : Signed) (a : W) : Signed := ⟨x.p*a,x.n*a⟩
def Signed.over (x : Signed) (a : ℕ) : Signed := ⟨(x.p-x.n)/w a,ceilW (x.n-x.p) a⟩
def Signed.max (x y : Signed) : Signed := ⟨x.p+(y.p+x.n-(x.p+y.n)),x.n⟩
def Signed.bit (x y : Signed) := 1-((x.p+y.n)-(x.n+y.p))

structure Ball where
  c : Signed
  e : W

def Ball.read (e : Expr) : Ball := ⟨Signed.read (.proj ``B 0 e),⟨.proj ``B 1 e⟩⟩
def Ball.unsigned (e : Expr) : Ball := ⟨⟨⟨.proj ``Q 0 e⟩,0⟩,⟨.proj ``Q 1 e⟩⟩
def Ball.write (x : Ball) := mkApp2 (mkConst ``B.mk) x.c.write x.e.e
def Ball.add (x y : Ball) : Ball := ⟨x.c.add y.c,x.e+y.e⟩
def Ball.sub (x y : Ball) : Ball := ⟨x.c.add y.c.minus,x.e+y.e⟩
def Ball.mul (x y : Ball) : Ball :=
  ⟨(x.c.mul y.c).over d,(x.c.mag*y.e+x.e*(y.c.mag+y.e))/w d+2⟩
def Ball.sq (x : Ball) : Ball :=
  let first : Ball := ⟨⟨w d,0⟩,2⟩
  let v := first.mul x
  v.mul v
def Ball.scale (x : Ball) (s : W) : Ball := ⟨x.c.smul s,x.e*s⟩
def Ball.div (x : Ball) (a : ℕ) : Ball := ⟨x.c.over a,x.e/w a+2⟩
def Ball.rat (x : Signed) (a : ℕ) : Ball := ⟨(x.smul (w d)).over a,2⟩
def Ball.value (x : W) := Ball.rat ⟨x,0⟩ (2^46)
def Ball.price (x : W) : Ball :=
  let v := Ball.rat ⟨x,w (2^62)⟩ (2^47)
  ⟨v.c,v.e+w (3*d/10^9+1)⟩
def Ball.lo (x : Ball) := x.c.add ⟨0,x.e⟩
def Ball.hi (x : Ball) := x.c.add ⟨x.e,0⟩
def Ball.tie (l h : Signed) : Ball := ⟨(l.add h).over 2,(h.p+l.n-(h.n+l.p))/2+1⟩
def Ball.big (x y : Ball) := Ball.tie (x.lo.max y.lo) (x.hi.max y.hi)
def Ball.zero : Ball := ⟨⟨0,0⟩,0⟩

def answer (a b c d : Ball) :=
  mkApp4 (mkConst ``Answer.mk) a.write b.write c.write d.write

def body : Expr :=
  let slant := Ball.read (mkBVar 7)
  let k := Signed.read (mkBVar 6)
  let frame := mkBVar 5
  let r := Ball.unsigned (mkBVar 4)
  let x := Ball.value ⟨mkBVar 3⟩
  let v := Ball.value ⟨mkBVar 2⟩
  let g := Ball.value ⟨mkBVar 1⟩
  let u := Ball.price ⟨mkBVar 0⟩
  let t := Ball.unsigned (.proj ``Frame 0 frame)
  let f := Ball.unsigned (.proj ``Frame 1 frame)
  let a := Ball.unsigned (.proj ``Frame 2 frame)
  let h := Ball.unsigned (.proj ``Frame 3 frame)
  let y := ((t.mul (r.sub x)).add u).add (slant.mul f)
  let y₀ := t.mul (a.sub (x.mul x))
  let y₁ := t.mul ((v.mul v).sub (x.mul x))
  let z := Ball.zero.big ((y.mul y₀).big (y.mul y₁))
  let b := (g.mul y).sq
  let cost := (((t.mul t).mul (r.sub x).sq).mul (r.add (x.scale 2))).div 3
  let height := (t.mul f).mul (h.sub (x.mul x))
  let m := (k.mul z.hi).bit (b.hi.smul (w (10^6)))
  answer cost height (z.scale m) (b.scale (1-m))

def compile : CoreM Unit :=
  compileF `TrackWindowScore.fast ``term
    [``B,``Z,``Frame,``Q,``Nat,``Nat,``Nat,``Nat] ``Answer body

end TrackWindowScore.Compiler
