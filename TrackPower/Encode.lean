module
public import TrackPower.Chunk
import all TrackPower.Chunk
@[expose] public section


/-! Compact row certificates. Proposed literals are computed in Lean.
Each block is checked by conversion against its exact slice of the
list, before the next block can extend the checked prefix. -/
namespace TrackPower.Moment.Generate
open Lean ThreeSat Packet Reference
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def listTy (t : Expr) := mkApp (mkConst ``List [.zero]) t
def literal {α : Type} (t : Expr) (f : α → Expr) (xs : List α) :=
  xs.foldr (fun x z => mkApp3 (mkConst ``List.cons [.zero]) t (f x) z)
    (mkApp (mkConst ``List.nil [.zero]) t)

def vecLit (x : Vector) : Expr :=
  let ty := mkConst ``Q
  let code := fun y : Q => mkApp2 (mkConst ``Q.mk) (mkRawNatLit y.m) (mkRawNatLit y.e)
  mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (listTy ty)
    (mkRawNatLit x.1) (literal ty code x.2)
def outLit (x : List Ends) :=
  literal (mkConst ``Ends)
    (fun p => mkApp2 (mkConst ``Ends.mk) (mkRawNatLit p.l) (mkRawNatLit p.h)) x

def equals (t x y : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) t x y
def refl (t x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) t x

def constant (n : Name) (ty code : Expr) : CoreM Unit :=
  addDecl (.defnDecl {name:=n,levelParams:=[],type:=ty,value:=code,hints:=.regular 24,safety:=.safe})

def verify (n : Name) (ty a b : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name:=n,levelParams:=[],type:=equals ty a b,value:=refl ty b})

def chunk (n : Name) (α β f xs : Expr) (i k : Nat) (lit : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ty := listTy β
  let v := mkApp6 (mkConst ``part) α β f xs (mkRawNatLit i) (mkRawNatLit k)
  constant n ty lit
  verify (n ++ `ok) ty v (mkConst n)
  if i%16 == 0 then IO.println s!"{n}: {k} entries verified in {(← IO.monoMsNow)-t} ms."

def joinChunks (n : Name) (α β f xs : Expr) (size step : Nat) : CoreM Unit := do
  let ty := listTy β
  let mut h := mkApp4 (mkConst ``start) α β f xs
  let mut t := mkApp (mkConst ``List.nil [.zero]) β
  for i in [0:(size+step-1)/step] do
    let a := i*step
    let b := min step (size-a)
    let nm := Name.num n a
    let w := mkConst nm
    h := mkAppN (mkConst ``extend) #[α,β,f,xs,mkRawNatLit a,mkRawNatLit b,t,w,h,mkConst (nm ++ `ok)]
    t := mkApp3 (mkConst ``List.append [.zero]) β t w
  constant n ty t
  let typ := equals ty (mkApp4 (mkConst ``List.map [.zero,.zero]) α β f xs) (mkConst n)
  let a := mkRawNatLit size
  let pf := mkApp8 (mkConst ``close) α β f xs a (mkConst n) h (refl (mkConst ``Nat) a)
  addDecl (.thmDecl {name:=n ++ `ok,levelParams:=[],type:=typ,value:=pf})

def literalMap {α β : Type} (n : Name) (a b f v : Expr) (g : β → Expr)
    (funct : α → β) (xs : List α) (step : Nat) (pilot : Bool := false) : CoreM Unit := do
  let t ← IO.monoMsNow
  for i in [0:(xs.length+step-1)/step] do
    let p := i*step
    let k := min step (xs.length-p)
    let l := literal b g (((xs.drop p).take k).map funct)
    chunk (Name.num n p) a b f v p k l
    if pilot then return
  joinChunks n a b f v xs.length step
  IO.println s!"{n}: {xs.length} verified in {(← IO.monoMsNow)-t} ms."

def leftList (a : Bool) :=
  mkApp2 (mkConst ``Array.toList [.zero]) (mkConst ``Mark) (mkConst (if a then ``left else ``right))
def inputs (k : Nat) (pilot : Bool := false) : CoreM Unit := do
  let r := mkConst ``Mark
  let s := mkConst ``TrackPower.Moment.Vector
  literalMap `TrackPower.Moment.C r s (mkConst ``cf) (leftList false) vecLit cf right.toList k pilot
  literalMap `TrackPower.Moment.R r s (mkConst ``rf) (leftList true) vecLit rf left.toList k pilot

end TrackPower.Moment.Generate

