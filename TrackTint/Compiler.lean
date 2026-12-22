module
public import TrackTint.Generate
import all TrackTint.Generate
@[expose] public section


/-!
Straight-line versions of the independent power-table checks. Each
program must be definitionally equal to the full Boolean at a variable
product index. Sharing is particularly important for the two children
of a squaring node. No generated number or program is an axiom.
-/
namespace TrackTint.Compiler
open Lean

structure Wrd where
  e : Expr

def lit (n : Nat) : Wrd := ⟨mkRawNatLit n⟩
instance (n : Nat) : OfNat Wrd n := ⟨lit n⟩
def op (f : Name) (x y : Wrd) := Wrd.mk (mkApp2 (mkConst f) x.e y.e)
instance : Add Wrd := ⟨op ``Nat.add⟩
instance : Sub Wrd := ⟨op ``Nat.sub⟩
instance : Mul Wrd := ⟨op ``Nat.mul⟩
instance : Div Wrd := ⟨op ``Nat.div⟩

def conj (x y : Expr) := mkApp2 (mkConst ``Bool.and) x y
def le (x y : Wrd) := mkApp2 (mkConst ``Nat.ble) x.e y.e

def unit : Wrd := lit (2^260)
structure Signed where
  p : Wrd
  n : Wrd

namespace Signed

def mag (x : Signed) := x.p-x.n+(x.n-x.p)
def add (x y : Signed) := Signed.mk (x.p+y.p) (x.n+y.n)
def neg (x : Signed) := Signed.mk x.n x.p
def scale (x : Signed) (m : Wrd) := Signed.mk (x.p*m) (x.n*m)
def mul (x y : Signed) := Signed.mk (x.p*y.p+x.n*y.n) (x.p*y.n+x.n*y.p)
def norm (x : Signed) :=
  Signed.mk ((x.p-x.n)/unit) ((x.n-x.p+lit (2^260-1))/unit)

end Signed

structure Real where
  c : Signed
  e : Wrd

namespace Real
def take (b : Expr) : Real :=
  let c := mkApp (mkConst ``TrackPower.B.c) b
  ⟨⟨⟨mkApp (mkConst ``TrackStability.Z.p) c⟩,⟨mkApp (mkConst ``TrackStability.Z.n) c⟩⟩,
    ⟨mkApp (mkConst ``TrackPower.B.e) b⟩⟩

def one := Real.mk ⟨unit,0⟩ 0
def zero := Real.mk ⟨0,0⟩ 0
def add (x y : Real) := Real.mk (x.c.add y.c) (x.e+y.e)
def sub (x y : Real) := Real.mk (x.c.add y.c.neg) (x.e+y.e)
def scale (x : Real) (m : Wrd) := Real.mk (x.c.scale m) (x.e*m)
def mul (x y : Real) :=
  Real.mk ((x.c.mul y.c).norm) ((x.c.mag*y.e+x.e*(y.c.mag+y.e))/unit+2)

def test (x : Real) (m u c f t : Wrd) :=
  let r := (x.c.scale m).add ((Signed.mk u c).scale f).neg
  conj (le u (2*c)) (le (r.mag+m*x.e) t)

end Real

structure Complex where
  re : Real
  im : Real

namespace Complex
def one := Complex.mk Real.one Real.zero
def mul (x y : Complex) :=
  Complex.mk ((x.re.mul y.re).sub (x.im.mul y.im))
    ((x.im.mul y.re).add (x.re.mul y.im))
end Complex

def digits (rows : Name) (k : Nat) (i : Wrd) :=
  op ``Nat.land (op ``Nat.shiftRight ⟨mkConst (Name.num rows k)⟩ (160*i)) (lit (2^160-1))

def tree {α : Type} (mul : α → α → α) (test : Nat → α → Expr) (x : α) (K : Nat) :
    Nat → Nat → α → Expr
  | 0,_,_ => mkConst ``Bool.true
  | h+1,k,y =>
    if k < K then
      let z := mul y y
      conj (conj (test k y) (tree mul test x K h (2*k) z))
        (tree mul test x K h (2*k+1) (mul z x))
    else mkConst ``Bool.true

def powers {α : Type} (one : α) (mul : α → α → α) (test : Nat → α → Expr)
    (x : α) (K h : Nat) :=
  conj (test 0 one) (tree mul test x K h 1 (mul (mul one one) x))

def program (N K h : Nat) (marks rows : Name) :=
  let i := Wrd.mk (mkBVar 0)
  let a := mkApp2 (mkConst ``Input.read) (mkConst marks) i.e
  let body :=
    if N = 0 then
      let w := Wrd.mk (mkApp (mkConst ``Input.weight) a)
      let m := Wrd.mk (mkApp (mkConst ``Input.count) a)
      let x := Real.take (mkApp (mkConst ``Input.real) a)
      let t := fun k (y : Real) =>
        (y.scale w).test m (digits rows k i) (lit (2*A)) (lit F) (lit (2*F))
      powers Real.one Real.mul t x K h
    else
      let z := mkApp2 (mkConst ``Input.imag) (mkRawNatLit N) a
      let x := Complex.mk (Real.take (mkApp (mkConst ``C.re) z))
        (Real.take (mkApp (mkConst ``C.im) z))
      let t := fun k (y : Complex) =>
        y.re.test 1 (digits rows k (lit (M-1)-i)) (lit A) (lit G) (lit G)
      powers Complex.one Complex.mul t x K h
  mkLambda `i .default (mkConst ``Nat) body

def original (N K h : Nat) (marks rows : Name) :=
  if N = 0 then mkApp2 (mkConst ``TrackTint.testR) (mkConst marks) (mkConst rows)
  else mkApp5 (mkConst ``TrackTint.testI) (mkRawNatLit N) (mkRawNatLit K)
    (mkRawNatLit h) (mkConst marks) (mkConst rows)

theorem transfer (f g : Nat → Bool) (e : f = g) (p : All f M) : All g M := e ▸ p

def specialize (N K h : Nat) (marks rows nm : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let ty := mkForall `i .default (mkConst ``Nat) (mkConst ``Bool)
  let body := ShareCommon.shareCommon' (program N K h marks rows)
  addDecl (.defnDecl {
    name:=nm, levelParams:=[], type:=ty, value:=body, hints:=.regular 24, safety:=.safe})
  let orig := original N K h marks rows
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst nm) orig
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst nm)
  addDecl (.thmDecl {name:=nm ++ `correct,levelParams:=[],type:=eq,value:=refl})
  IO.println s!"Power check N={N}, K={K} specialized in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-hb} raw heartbeats."

def verify (N K h : Nat) (marks rows nm out : Name) (block : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let f := mkConst nm
  let pr := nm ++ `ok
  Build.prove pr f M block
  let g := original N K h marks rows
  let goal := mkApp2 (mkConst ``All) g (mkRawNatLit M)
  let v := mkApp4 (mkConst ``transfer) f g (mkConst (nm ++ `correct)) (mkConst pr)
  addDecl (.thmDecl {name:=out,levelParams:=[],type:=goal,value:=v})
  IO.println s!"Checked {M} × {K} powers in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-hb} raw heartbeats."

end TrackTint.Compiler
