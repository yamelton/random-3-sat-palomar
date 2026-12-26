module
public import TrackPower.Make
import all TrackPower.Make
@[expose] public section

/-!
Compile the fixed mark degrees to a shared binary ladder. The kernel first
checks the entire program with arbitrary square, multiply and fold functions.
All samples then use the same graph with their own exact ball arithmetic.
-/
namespace TrackPower.PowerPlan
open Lean ThreeSat.Packet

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

abbrev Plan := (Q → Q) → (Q → Q) → {α : Type} → (α → Mark → Q → α) → α → α

def path (sq times : Q → Q) (k : ℕ) : ℕ → Q
  | 0 => Q.unit
  | j+1 =>
    if k = 0 then Q.unit else
    let u := sq (path sq times (k/2) j)
    if k%2 = 0 then u else times u

def schedule (l : List Mark) : Plan := fun sq times {_} action init =>
  l.foldl (fun s m => action s m (path sq times m.degree 62)) init

def square (u : Q) : Q :=
  ⟨Nat.shiftRight (Nat.mul u.m u.m) 260,
   Nat.add (Nat.shiftRight (Nat.mul u.e (Nat.add (Nat.add u.m u.m) u.e)) 260) 2⟩

def timesBase (x : Q) (neg : Bool) (u : Q) : Q :=
  let v := Nat.mul u.m x.m
  ⟨Nat.shiftRight (bif neg then Nat.add v (d-1) else v) 260,
   Nat.add (Nat.shiftRight
     (Nat.add (Nat.mul u.m x.e) (Nat.mul u.e (Nat.add x.m x.e))) 260) 2⟩

theorem square_eq (u : Q) : square u = u.mul u false := by
  change Q.mk ((u.m*u.m) >>> 260) (((u.e*(u.m+u.m+u.e)) >>> 260) + 2) = _
  rw [show u.e*(u.m+u.m+u.e) = u.m*u.e+u.e*(u.m+u.e) by ring]
  simp [Q.mul,Nat.shiftRight_eq_div_pow,d]

theorem timesBase_eq (x : Q) (neg : Bool) (u : Q) : timesBase x neg u = u.mul x neg := by
  cases neg <;> simp [timesBase,Q.mul,Nat.shiftRight_eq_div_pow,d]

theorem path_eq (x : Q) (neg : Bool) (k j : ℕ) :
    path square (timesBase x neg) k j = x.ladder neg k j := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    simp only [path,Q.ladder,ih,square_eq,timesBase_eq]

def applyPlan (p : Plan) (neg : Bool) (x : Q) {α : Type}
    (act : α → Mark → B → α) (init : α) : α :=
  p square (timesBase x neg) (fun u m q =>
    act u m (q.into (if m.degree%2=0 then false else neg))) init

theorem apply_eq (l : List Mark) (neg : Bool) (x : Q) {α : Type}
    (act : α → Mark → B → α) (init : α) :
    applyPlan (schedule l) neg x act init =
    l.foldl (fun u m => act u m (x.pow neg m.degree)) init := by
  simp only [applyPlan,schedule,path_eq,Q.pow]

def sum (a neg : Bool) (p : Plan) (m e : Nat) : B × B :=
  let x := Q.mk m e
  applyPlan p neg x (fun s node power =>
    let v := lens node
    let t := (v.mul v).mul (if a then power.sub (x.into neg) else power)
    (s.1.add t,s.2.add (t.mul (bend node)))) (B.zero,B.zero)

theorem sum_eq (a neg : Bool) (l : List Mark) (p : Plan) (h : p = schedule l) :
    sum a neg p = aggregate a neg l := by
  subst p
  funext m e
  rw [sum,apply_eq]
  rfl

theorem rule_eq (a neg : Bool) (l : List Mark) (p : Plan) (h : p = schedule l) :
    join a neg (sum a neg p) = rule a neg l :=
  joined a neg l _ _ (sum_eq a neg l p h) rfl

namespace Build
open TrackPower.Make

def planName (a : Bool) := if a then `TrackPower.Left.plan else `TrackPower.Right.plan

def literalMark (m : Mark) :=
  mkApp3 (mkConst ``Mark.mk) (mkRawNatLit m.degree) (toExpr m.coeff) (toExpr m.angle)

def program (l : List Mark) : Expr := Id.run do
  let mut cache : Std.HashMap Nat Expr := ({} : Std.HashMap Nat Expr).insert 0 (mkConst ``Q.unit)
  let mut out := mkBVar 0
  for m in l do
    let mut k := m.degree
    let mut stack := #[]
    while !cache.contains k do
      stack := stack.push k
      k := k / 2
    let mut t := cache.getD k (mkConst ``Q.unit)
    for n in stack.reverse do
      t := mkApp (mkBVar 4) t
      if n%2 == 1 then t := mkApp (mkBVar 3) t
      cache := cache.insert n t
    out := mkApp3 (mkBVar 1) out (literalMark m) t
  let q := mkConst ``Q
  let fn := mkForall .anonymous .default q q
  let step := mkForall .anonymous .default (mkBVar 0) <|
    mkForall .anonymous .default (mkConst ``Mark) <|
      mkForall .anonymous .default q (mkBVar 3)
  return ShareCommon.shareCommon' <|
    mkLambda `sq .default fn <| mkLambda `times .default fn <|
      mkLambda `α .implicit (mkSort 1) <| mkLambda `action .default step <|
        mkLambda `init .default (mkBVar 1) out

def install (a : Bool) : CoreM Unit := do
  let target := mkApp (mkConst ``schedule) (listExpr a)
  let n := planName a
  let t ← IO.monoMsNow
  let ty := mkConst ``Plan
  -- Only the low 62 bits are consumed by the reference ladder.
  if (data a).any (fun m => 2^62 ≤ m.degree) then
    throwError "power exceeds the 62-step ladder"
  let code := program (data a).toList
  addDecl (.defnDecl {name:=n,levelParams:=[],type:=ty,value:=code,hints:=.regular 24,safety:=.safe})
  let goal := mkApp3 (mkConst ``Eq [2]) ty (mkConst n) target
  let pf := mkApp2 (mkConst ``Eq.refl [2]) ty (mkConst n)
  addDecl (.thmDecl {name:=n ++ `correct,levelParams:=[],type:=goal,value:=pf})
  IO.println s!"{n}: plan checked in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

def buildRule (name : Name) (a neg : Bool) : CoreM Unit := do
  let p := mkConst (planName a)
  let sumFn := mkApp3 (mkConst ``sum) (bool a) (bool neg) p
  let code := mkApp3 (mkConst ``join) (bool a) (bool neg) sumFn
  let ty := mkConst ``Rule
  addDecl (.defnDecl {name:=name,levelParams:=[],type:=ty,value:=code,hints:=.regular 24,safety:=.safe})
  let h := mkApp5 (mkConst ``rule_eq) (bool a) (bool neg) (listExpr a) p
    (mkConst (planName a ++ `correct))
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name) (original a neg)
  addDecl (.thmDecl {name:=name ++ `correct,levelParams:=[],type:=goal,value:=h})

end Build
end TrackPower.PowerPlan
