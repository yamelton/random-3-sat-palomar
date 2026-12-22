module
public import TrackPower.Invoice
import all TrackPower.Invoice
@[expose] public section


/-! Specialize the arithmetic once for the exact submitted tables.
Equivalence of each specialization is a kernel-checked equality. -/
namespace TrackPower.Signal.Emit
open Lean ThreeSat.Packet TrackPower.Make
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def param (i : Nat) := W.mk (mkBVar i)
def input (i : Nat) := A.mk (param (i+2)) (param (i+1)) (param i)

structure X where
  re : A
  im : A

def X.mul (z w : X) :=
  X.mk ((z.re.mul w.re).sub (z.im.mul w.im))
    ((z.im.mul w.re).add (z.re.mul w.im))
def X.ladder (x : X) (k : ℕ) : ℕ → X
  | 0 => ⟨A.one,A.zero⟩
  | j+1 =>
    if k=0 then ⟨A.one,A.zero⟩ else
    let a := ladder x (k/2) j
    let u := a.mul a
    if k%2=0 then u else u.mul x
def X.encode (x : X) :=
  mkApp2 (mkConst ``C.mk) x.re.encode x.im.encode

def tab (m : Nat) (type : Name) (xs : List Expr) :=
  let ty := mkConst type
  let body := xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [.zero]) ty x r)
    (mkApp (mkConst ``List.nil [.zero]) ty)
  ShareCommon.shareCommon' <| (List.range m).foldl (fun v j =>
    mkLambda (.num `n j) .default (mkConst ``Nat) v) body

def signalCode (a neg : Bool) :=
  let x := U.mk (param 4) (param 3)
  let t := input 0
  tab 5 ``B <| (data a).toList.map fun m =>
    let p := x.pow neg m.degree
    let y := if a then p.sub (x.into neg) else p
    let v := if a then A.one else t.mul t
    (((A.coef m.coeff).mul y).mul v).encode

def rayCode (a : Bool) :=
  let x := U.mk (param 1) (param 0)
  tab 2 ``Q <| (List.range 41).map fun i =>
    let q := x.ladder false (level a i) 62
    mkApp2 (mkConst ``Q.mk) q.m.out q.e.out

def phaseCode :=
  let z := X.mk (input 3) (input 0)
  tab 6 ``C <| (List.range 183).map fun j => (z.ladder (2*j+1) 9).encode

def group (a : Bool) := if a then `TrackPower.Front else `TrackPower.Rear
def pen (a neg : Bool) := group a ++ (if neg then `negative else `positive)
def ray (a : Bool) := group a ++ `rays
def ph := `TrackPower.Both.phases
def fee (a : Bool) := if a then `TrackMidpoint.frontCost else `TrackMidpoint.rearCost
def phasesDef : CoreM Unit := register ph phaseCode (mkConst ``phases) (mkConst ``Phases)
-- As in Make.build, keep the exact rule until the arguments are concrete.
def raysDef (a : Bool) : CoreM Unit := do
  let target := mkApp (mkConst ``rays) (bool a)
  register (ray a) target target (mkConst ``Rays)
def paintDef (a neg : Bool) : CoreM Unit := do
  let target := mkApp3 (mkConst ``signals) (bool a) (bool neg) (listExpr a)
  register (pen a neg) target target (mkConst ``Painter)

def sample (a neg b : Bool) :=
  mkApp7 (mkConst ``probe) (bool a) (bool neg) (bool b) (mkConst (pen a neg))
    (mkConst (ray a)) (mkConst ph) (mkConst (fee a))

def check (nm : Name) (a neg b : Bool) (start size : Nat) : CoreM Unit :=
  proveRange (group a ++ nm) (sample a neg b) start size 1

end TrackPower.Signal.Emit

