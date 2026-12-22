module
public import Lean
@[expose] public section


/-! Small expression builders for sharing kernel arithmetic. Each
registered definition is compared by conversion against its target. -/
namespace TrackSlope.Raw
open Lean

structure N where
  e : Expr

def lit (n : Nat) := N.mk (mkRawNatLit n)
instance (n : Nat) : OfNat N n := ⟨lit n⟩
def op (f : Name) (x y : N) := N.mk (mkApp2 (mkConst f) x.e y.e)
instance : Add N := ⟨op ``Nat.add⟩
instance : Sub N := ⟨op ``Nat.sub⟩
instance : Mul N := ⟨op ``Nat.mul⟩
instance : Div N := ⟨op ``Nat.div⟩
instance : Mod N := ⟨op ``Nat.mod⟩
def N.shr (x y : N) := op ``Nat.shiftRight x y
def N.shl (x y : N) := op ``Nat.shiftLeft x y
def N.mask (x : N) (w : Nat) := op ``Nat.land x (lit (2^w-1))
def N.low (x y : N) := x-(x-y)
def N.sq (x : N) := op ``Nat.pow x 2
def N.le (x y : N) := mkApp2 (mkConst ``Nat.ble) x.e y.e
def N.eq (x y : N) := mkApp2 (mkConst ``Nat.beq) x.e y.e
def N.choose (c : Expr) (x y : N) := N.mk
  (mkApp4 (mkConst ``cond [.succ .zero]) (mkConst ``Nat) c x.e y.e)
def conj (a b : Expr) := mkApp2 (mkConst ``Bool.and) a b

structure S where
  p : N
  n : N

namespace S

def add (x y : S) := S.mk (x.p+y.p) (x.n+y.n)
def neg (x : S) := S.mk x.n x.p
def mag (x : S) := x.p-x.n+(x.n-x.p)
def scale (x : S) (m : N) := S.mk (x.p*m) (x.n*m)
def mul (x y : S) := S.mk (x.p*y.p+x.n*y.n) (x.p*y.n+x.n*y.p)
def div (x : S) (m : N) := S.mk ((x.p-x.n)/m) ((x.n-x.p+(m-1))/m)

end S

def nt := mkConst ``Nat
def input (i : Nat) := N.mk (mkBVar i)

def register (nm : Name) (ty body original : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  addDecl (.defnDecl {
    name:=nm,levelParams:=[],type:=ty,value:=ShareCommon.shareCommon' body,
    hints:=.regular 24,safety:=.safe})
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst nm) original
  let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst nm)
  addDecl (.thmDecl {name:=nm ++ `correct,levelParams:=[],type:=eq,value:=proof})
  IO.println s!"{nm} checked in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."

def fn (args : List (Name × Expr)) (body : Expr) :=
  args.foldr (fun (n,t) b => mkLambda n .default t b) body

def ty (args : List (Name × Expr)) (out : Expr) :=
  args.foldr (fun (n,t) b => mkForall n .default t b) out

def specialize (nm : Name) (args : List (Name × Expr)) (out body orig : Expr) : CoreM Unit :=
  register nm (ty args out) (fn args body) orig

end TrackSlope.Raw
