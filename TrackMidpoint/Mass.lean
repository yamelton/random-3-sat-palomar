module
public import TrackMidpoint.Project
import all TrackMidpoint.Project
@[expose] public section


/-! Verify both inequalities used by the midpoint argument from a single
table of enclosure values. All terms retain the original scale, including
the extra front factor and the majorant used by the omission bound. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Weights ThreeSat.Enclosure ThreeSat.Radar ThreeSat.Midpoint

def adjusted (a : Bool) (v : Box) := v.scale (if a then 2 else 1)
def upperTest (a : Bool) (x : Item) (v : Box) :=
  decide ((adjusted a v).hi * W^2 ≤ x.wt^2 * D)
def mass (a : Bool) (x : Item) (v : Box) :=
  let u := adjusted a v
  let z := if a then u * major x.key else u
  max 0 z.lo

structure Fees (a : Bool) (xs : List Item) (ms : List Int) : Prop where
  paid_ok : xs.all (paid a) = true
  mass_ok : xs.map (fun x => lower a x.key) = ms

theorem fees_nil (a : Bool) : Fees a [] [] := ⟨rfl,rfl⟩

theorem fees_cons (a : Bool) (x : Item) (xs : List Item) (m : Int) (ms : List Int) (v : Box)
    (hw : wt a 14 x.key = v) (hu : upperTest a x v = true) (hm : mass a x v = m)
    (h : Fees a xs ms) : Fees a (x::xs) (m::ms) := by
  subst v
  constructor
  · rw [List.all_cons,Bool.and_eq_true]
    exact ⟨hu,h.paid_ok⟩
  · rw [List.map_cons,h.mass_ok]
    exact congrArg (fun y => y :: ms) hm

theorem fees_append (a : Bool) (xs ys : List Item) (ms ns : List Int)
    (h : Fees a xs ms) (h' : Fees a ys ns) : Fees a (xs++ys) (ms++ns) := by
  constructor
  · rw [List.all_append,h.paid_ok,h'.paid_ok]
    rfl
  · rw [List.map_append,h.mass_ok,h'.mass_ok]

noncomputable def prefixSum : List Int → Nat → Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => 0)
    (fun x _ ih n => Nat.casesOn n 0 (fun k => x + ih k))

theorem prefixSum_eq (xs : List Int) (n : Nat) :
    prefixSum xs n = (xs.take n).sum := by
  induction xs generalizing n with
  | nil => simp; rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change x + prefixSum xs k = (x::xs.take k).sum
      rw [ih,List.sum_cons]

theorem subtotal_of_fees {A : Chart} {a : Bool} {xs : List Item} {ms : List Int}
    (hi : items A = xs) (hf : Fees a xs ms) (n : Nat) (hn : n ≤ A.size) :
    subtotal a A n = prefixSum ms n := by
  rw [subtotal_items A a n hn,hi,hf.mass_ok,prefixSum_eq]

namespace Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def parseInt (e : Expr) : CoreM Int := do
  let .lit (.natVal n) := e.appArg! | throwError "expected numeral"
  if e.isAppOfArity `Int.ofNat 1 then return Int.ofNat n
  if e.isAppOfArity `Int.negSucc 1 then return Int.negSucc n
  throwError "expected integer"

def tableValue (a : Bool) (x : Item) : CoreM (Expr × Expr × Int) := do
  let j := x.key.1
  let k := match x.key.2 with | .ofNat m => m | .negSucc m => m
  let name := WeightTable.valueName a 14 j k
  let some (.thmInfo info) := (← getEnv).find? name | throwError "missing {name}"
  let v := info.type.appArg!
  unless v.isAppOfArity `ThreeSat.Enclosure.Box.mk 2 do throwError "expected interval literal"
  let value := Box.mk (← parseInt v.getAppArgs[0]!) (← parseInt v.getAppArgs[1]!)
  let pr := match x.key.2 with
    | .ofNat _ => mkConst name
    | .negSucc _ => mkApp6 (mkConst `TrackMidpoint.WeightTable.negative) (WeightTable.bool a)
        (mkRawNatLit 14) (mkRawNatLit j) (mkRawNatLit k) v (mkConst name)
  return (v,pr,mass a x value)

def masses (rear : Bool) :=
  if rear then `TrackMidpoint.rearMass else `TrackMidpoint.frontMass
def feesName (rear : Bool) :=
  if rear then `TrackMidpoint.rear_fees else `TrackMidpoint.front_fees
def feesProp (a xs ms : Expr) := mkApp3 (mkConst `TrackMidpoint.Fees) a xs ms

def chargePart (rear : Bool) (i : Nat) (xs : Array Item) : CoreM (Expr × Expr × Expr) := do
  let a := WeightTable.bool (!rear)
  let mut entries := lnil itemType
  let mut costs := lnil (mkConst `Int)
  let mut proof := mkApp (mkConst `TrackMidpoint.fees_nil) a
  for x in xs.reverse do
    let (v,p,m) ← tableValue (!rear) x
    let val := WeightTable.int m
    let e := itemExpr x
    proof := mkApp10 (mkConst `TrackMidpoint.fees_cons) a e entries val costs v
      p reflTrue (refl (mkConst `Int) val) proof
    entries := lcons itemType e entries
    costs := lcons (mkConst `Int) val costs
  let name := Name.num (feesName rear) i
  prove name (feesProp a entries costs) proof
  return (entries,costs,mkConst name)

def charges (rear : Bool) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ss ← strings rear
  let a := WeightTable.bool (!rear)
  let mut entries := lnil itemType
  let mut costs := lnil (mkConst `Int)
  let mut proof := mkApp (mkConst `TrackMidpoint.fees_nil) a
  for j in [0:ss.size] do
    let i := ss.size-1-j
    let start ← IO.monoMsNow
    let (es,ms,pr) ← chargePart rear i (headers rear ss[i]!)
    proof := mkApp7 (mkConst `TrackMidpoint.fees_append) a es entries ms costs pr proof
    entries := mkApp3 (mkConst `List.append [.zero]) itemType es entries
    costs := mkApp3 (mkConst `List.append [.zero]) (mkConst `Int) ms costs
    IO.println s!"{feesName rear}.{i} checked in {(← IO.monoMsNow)-start}ms"
    (← IO.getStdout).flush
  declare (masses rear) (ltype (mkConst `Int)) costs
  prove (feesName rear) (feesProp a (mkConst (header rear)) (mkConst (masses rear))) proof
  IO.println s!"{feesName rear} complete in {(← IO.monoMsNow)-t}ms"
  (← IO.getStdout).flush

end Build
end TrackMidpoint
